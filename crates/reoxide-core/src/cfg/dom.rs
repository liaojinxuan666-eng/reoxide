use crate::cfg::build_predecessors;
use crate::ir::IrFunction;
use std::collections::{BTreeMap, BTreeSet, HashMap};

const VIRTUAL_EXIT: u64 = u64::MAX;

#[derive(Debug, Clone)]
pub struct NaturalLoop {
    pub header: u64,
    pub latches: Vec<u64>,
    pub body: BTreeSet<u64>,
    pub exits: BTreeSet<u64>,
}

#[derive(Debug, Clone)]
pub struct DomInfo {
    pub rpo: Vec<u64>,
    pub rpo_pos: HashMap<u64, usize>,
    pub preds: BTreeMap<u64, Vec<u64>>,
    pub idom: HashMap<u64, u64>,
    pub ipdom: HashMap<u64, u64>,
    pub loops: BTreeMap<u64, NaturalLoop>,
}

impl DomInfo {
    pub fn compute(func: &IrFunction) -> Self {
        let preds = build_predecessors(func);
        let rpo = compute_rpo(func);
        let mut rpo_pos = HashMap::with_capacity(rpo.len());
        for (i, &n) in rpo.iter().enumerate() {
            rpo_pos.insert(n, i);
        }
        let idom = compute_idom(func.entry, &rpo, &rpo_pos, &preds);
        let ipdom = compute_ipdom(func, &rpo);
        let loops = find_natural_loops(func, &preds, &idom);
        Self {
            rpo,
            rpo_pos,
            preds,
            idom,
            ipdom,
            loops,
        }
    }

    /// Returns the reverse-postorder index of `node` (0 is function entry), if reachable.
    pub fn rpo_index(&self, node: u64) -> Option<usize> {
        self.rpo_pos.get(&node).copied()
    }

    /// Returns true if `a` dominates `b`.
    pub fn dominates(&self, a: u64, mut b: u64) -> bool {
        if a == b {
            return true;
        }
        let mut guard = 0;
        while let Some(&parent) = self.idom.get(&b) {
            if parent == a {
                return true;
            }
            if parent == b || guard > self.rpo.len() + 2 {
                break;
            }
            b = parent;
            guard += 1;
        }
        false
    }

    /// Returns the immediate post-dominator of `node`, or `None` if it is the virtual exit.
    pub fn immediate_post_dom(&self, node: u64) -> Option<u64> {
        self.ipdom
            .get(&node)
            .copied()
            .filter(|&p| p != VIRTUAL_EXIT && p != node)
    }

    pub fn loop_at(&self, header: u64) -> Option<&NaturalLoop> {
        self.loops.get(&header)
    }
}

fn compute_rpo(func: &IrFunction) -> Vec<u64> {
    let mut visited: std::collections::HashSet<u64> =
        std::collections::HashSet::with_capacity(func.blocks.len());
    let mut postorder = Vec::with_capacity(func.blocks.len());
    // Iterative DFS to avoid call-stack overflow on very large functions.
    let mut stack: Vec<(u64, bool)> = Vec::with_capacity(func.blocks.len());
    if func.blocks.contains_key(&func.entry) {
        stack.push((func.entry, false));
    }
    while let Some((u, expanded)) = stack.pop() {
        if expanded {
            postorder.push(u);
            continue;
        }
        if !visited.insert(u) {
            continue;
        }
        stack.push((u, true));
        if let Some(blk) = func.blocks.get(&u) {
            let succs = blk.term.successors();
            for s in succs.into_iter().rev() {
                if func.blocks.contains_key(&s) && !visited.contains(&s) {
                    stack.push((s, false));
                }
            }
        }
    }
    postorder.reverse();
    postorder
}

/// Cooper-Harvey-Kennedy iterative immediate dominator algorithm using dense RPO indices.
fn compute_idom(
    entry: u64,
    rpo: &[u64],
    rpo_idx: &HashMap<u64, usize>,
    preds: &BTreeMap<u64, Vec<u64>>,
) -> HashMap<u64, u64> {
    let n = rpo.len();
    if n == 0 {
        return HashMap::new();
    }
    const UNDEF: usize = usize::MAX;
    let entry_idx = rpo_idx.get(&entry).copied().unwrap_or(0);

    // Pre-resolve predecessors to dense RPO indices so the inner fixed-point loop does zero hashing.
    let mut dense_preds: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (i, &b) in rpo.iter().enumerate() {
        if let Some(ps) = preds.get(&b) {
            dense_preds[i] = ps.iter().filter_map(|p| rpo_idx.get(p).copied()).collect();
        }
    }

    let mut idom: Vec<usize> = vec![UNDEF; n];
    idom[entry_idx] = entry_idx;

    let intersect = |mut b1: usize, mut b2: usize, idom: &[usize]| -> usize {
        let mut guard = 0;
        let limit = n * 2 + 4;
        while b1 != b2 && guard < limit {
            guard += 1;
            while b1 > b2 {
                let p = idom[b1];
                if p == UNDEF || p == b1 {
                    return entry_idx;
                }
                b1 = p;
            }
            while b2 > b1 {
                let p = idom[b2];
                if p == UNDEF || p == b2 {
                    return entry_idx;
                }
                b2 = p;
            }
        }
        b1
    };

    let mut changed = true;
    while changed {
        changed = false;
        for b in 0..n {
            if b == entry_idx {
                continue;
            }
            let mut new_idom = UNDEF;
            for &p in &dense_preds[b] {
                if idom[p] != UNDEF {
                    new_idom = if new_idom == UNDEF {
                        p
                    } else {
                        intersect(p, new_idom, &idom)
                    };
                }
            }
            if new_idom != UNDEF && idom[b] != new_idom {
                idom[b] = new_idom;
                changed = true;
            }
        }
    }

    let mut out = HashMap::with_capacity(n);
    for (i, &p) in idom.iter().enumerate() {
        if p != UNDEF {
            out.insert(rpo[i], rpo[p]);
        }
    }
    out
}

/// Computes immediate post-dominators using a reversed CFG rooted at `VIRTUAL_EXIT`.
fn compute_ipdom(func: &IrFunction, rpo: &[u64]) -> HashMap<u64, u64> {
    let mut rev_succs: HashMap<u64, Vec<u64>> = HashMap::with_capacity(rpo.len() + 1);
    let mut rev_preds: BTreeMap<u64, Vec<u64>> = BTreeMap::new();

    for &n in rpo {
        rev_succs.entry(n).or_default();
        rev_preds.entry(n).or_default();
    }
    rev_succs.entry(VIRTUAL_EXIT).or_default();
    rev_preds.entry(VIRTUAL_EXIT).or_default();

    for &u in rpo {
        let succs: Vec<u64> = func
            .blocks
            .get(&u)
            .map(|b| {
                b.term
                    .successors()
                    .into_iter()
                    .filter(|s| func.blocks.contains_key(s))
                    .collect()
            })
            .unwrap_or_default();
        if succs.is_empty() {
            rev_succs.entry(VIRTUAL_EXIT).or_default().push(u);
            rev_preds.entry(u).or_default().push(VIRTUAL_EXIT);
        } else {
            for s in succs {
                rev_succs.entry(s).or_default().push(u);
                rev_preds.entry(u).or_default().push(s);
            }
        }
    }

    // Iterative reverse RPO from VIRTUAL_EXIT.
    let mut visited: std::collections::HashSet<u64> =
        std::collections::HashSet::with_capacity(rpo.len() + 1);
    let mut post = Vec::with_capacity(rpo.len() + 1);
    fn dfs_rev(
        start: u64,
        rev_succs: &HashMap<u64, Vec<u64>>,
        visited: &mut std::collections::HashSet<u64>,
        post: &mut Vec<u64>,
    ) {
        let mut stack: Vec<(u64, bool)> = vec![(start, false)];
        while let Some((u, expanded)) = stack.pop() {
            if expanded {
                post.push(u);
                continue;
            }
            if !visited.insert(u) {
                continue;
            }
            stack.push((u, true));
            if let Some(ns) = rev_succs.get(&u) {
                for &n in ns.iter().rev() {
                    if !visited.contains(&n) {
                        stack.push((n, false));
                    }
                }
            }
        }
    }
    dfs_rev(VIRTUAL_EXIT, &rev_succs, &mut visited, &mut post);
    // Attach any infinite-loop nodes that couldn't reach VIRTUAL_EXIT.
    for &n in rpo.iter().rev() {
        if !visited.contains(&n) {
            rev_succs.entry(VIRTUAL_EXIT).or_default().push(n);
            rev_preds.entry(n).or_default().push(VIRTUAL_EXIT);
            dfs_rev(n, &rev_succs, &mut visited, &mut post);
        }
    }
    post.reverse();

    let mut rev_rpo_idx = HashMap::with_capacity(post.len());
    for (i, &n) in post.iter().enumerate() {
        rev_rpo_idx.insert(n, i);
    }
    compute_idom(VIRTUAL_EXIT, &post, &rev_rpo_idx, &rev_preds)
}

fn find_natural_loops(
    func: &IrFunction,
    preds: &BTreeMap<u64, Vec<u64>>,
    idom: &HashMap<u64, u64>,
) -> BTreeMap<u64, NaturalLoop> {
    let dominates = |a: u64, mut b: u64| -> bool {
        if a == b {
            return true;
        }
        let mut guard = 0;
        while let Some(&p) = idom.get(&b) {
            if p == a {
                return true;
            }
            if p == b || guard > func.blocks.len() + 2 {
                break;
            }
            b = p;
            guard += 1;
        }
        false
    };

    let mut loops: BTreeMap<u64, NaturalLoop> = BTreeMap::new();

    for (&u, blk) in &func.blocks {
        for h in blk.term.successors() {
            if func.blocks.contains_key(&h) && dominates(h, u) {
                // Back-edge u -> h found! Collect natural loop body.
                let entry = loops.entry(h).or_insert_with(|| {
                    let mut body = BTreeSet::new();
                    body.insert(h);
                    NaturalLoop {
                        header: h,
                        latches: Vec::new(),
                        body,
                        exits: BTreeSet::new(),
                    }
                });
                if !entry.latches.contains(&u) {
                    entry.latches.push(u);
                }
                let mut stack = vec![u];
                while let Some(node) = stack.pop() {
                    if entry.body.insert(node)
                        && let Some(ps) = preds.get(&node) {
                            for &p in ps {
                                if !entry.body.contains(&p) {
                                    stack.push(p);
                                }
                            }
                        }
                }
            }
        }
    }

    // Compute loop exits (targets outside body reachable from inside body).
    for lp in loops.values_mut() {
        let mut exits = BTreeSet::new();
        for &b in &lp.body {
            if let Some(blk) = func.blocks.get(&b) {
                for s in blk.term.successors() {
                    if !lp.body.contains(&s) {
                        exits.insert(s);
                    }
                }
            }
        }
        lp.exits = exits;
    }

    loops
}
