pub mod dataflow;
pub mod globals;
pub mod idioms;
pub mod stack;
pub mod structs;
pub mod switch;
pub mod types;

use crate::analysis::types::InferredSig;
use crate::ir::IrFunction;
use crate::loader::BinaryImage;
use std::collections::HashMap;

/// Runs the complete IR decompilation analysis and optimization pipeline on a lifted function.
pub fn analyze_function(
    func: &mut IrFunction,
    image: &BinaryImage,
    known_sigs: &HashMap<String, InferredSig>,
) {
    // 1. Fuse architectural condition flags (`cmp`/`test`/`subs`/`ucomisd` + `jcc`/`setcc`/`cmovcc`/`csel`).
    stack::fuse_flags(func);

    // 2. Track SP/FP frame offsets, promote stack slots, strip prologues/epilogues & stack canaries.
    let call_sp_offsets = stack::normalize_stack_frame(func);

    // 3. Simplify & resolve string/global address idioms (like ARM64 `adrp+add`) before ABI call recovery.
    dataflow::simplify_expressions(func);
    idioms::recover_idioms(func, image, known_sigs);

    // 4. Early intra-block propagation + jump-table switch recovery so case blocks are linked into CFG
    //    before ABI parameter liveness and dead-code elimination run!
    if func
        .blocks
        .values()
        .any(|b| matches!(b.term, crate::ir::Terminator::IndirectJump(_)))
    {
        dataflow::propagate_within_blocks(func);
        dataflow::simplify_expressions(func);
        idioms::recover_idioms(func, image, known_sigs);
        switch::recover_jump_table_switches(func, image);
        crate::cfg::prune_unreachable(func);
    }

    // 5. Recover ABI parameters (int & float), outgoing call arguments, and return values.
    stack::recover_abi_and_calls(func, image, known_sigs, &call_sp_offsets);

    // 6. Iterative dataflow optimization loop: copy/expr propagation, param spill promotion,
    //    array indexing & compiler idioms, call inlining, dead-code elimination.
    for _ in 0..4 {
        dataflow::propagate_within_blocks(func);
        stack::promote_entry_param_spills(func);
        stack::promote_register_params(func);
        dataflow::simplify_expressions(func);
        idioms::recover_idioms(func, image, known_sigs);
        dataflow::inline_single_use_calls(func);
        let changed = dataflow::eliminate_dead_code(func);
        dataflow::collapse_empty_trampolines(func);
        if !changed {
            break;
        }
    }

    // 7. Infer high-level C types (pointers, constness, signedness, floats, widths, return type).
    types::infer_types(func, known_sigs);

    // 8. Recover struct definitions (including linked-list `Node` types) and rewrite `ptr->field` accesses!
    structs::recover_structs(func);

    // 9. Recover referenced global variables and `.rodata` constant lookup tables (`g_counter`, `CSWTCH_5`).
    globals::recover_globals(func, image);

    // 10. Re-run lightweight type propagation so struct & global types flow cleanly to locals and return type.
    if !func.structs.is_empty() || !func.globals.is_empty() {
        types::infer_types(func, known_sigs);
    }
}
