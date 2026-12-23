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
    pub preds: BTreeMap<u64, Vec<u64>>,
    pub idom: HashMap<u64, u64>,
    pub ipdom: HashMap<u64, u64>,
    pub loops: BTreeMap<u64, NaturalLoop>,
}

impl DomInfo {
    pub fn compute(func: &IrFunction) -> Self {
        let preds = build_predecessors(func);
        let rpo = compute_rpo(func);
        let idom = compute_idom(func.entry, &rpo, &preds);
        let ipdom = compute_ipdom(func, &rpo);
        let loops = find_natural_loops(func, &preds, &idom);
        Self {
            rpo,
            preds,
            idom,
            ipdom,
            loops,
        }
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
    let mut visited = BTreeSet::new();
    let mut postorder = Vec::new();
    fn dfs(
        u: u64,
        func: &IrFunction,
        visited: &mut BTreeSet<u64>,
        postorder: &mut Vec<u64>,
    ) {
        if !visited.insert(u) {
            return;
        }
        if let Some(blk) = func.blocks.get(&u) {
            for s in blk.term.successors() {
                if func.blocks.contains_key(&s) {
                    dfs(s, func, visited, postorder);
                }
            }
        }
        postorder.push(u);
    }
    dfs(func.entry, func, &mut visited, &mut postorder);
    postorder.reverse();
    postorder
}

/// Cooper-Harvey-Kennedy iterative immediate dominator algorithm.
fn compute_idom(
    entry: u64,
    rpo: &[u64],
    preds: &BTreeMap<u64, Vec<u64>>,
) -> HashMap<u64, u64> {
    let mut rpo_idx: HashMap<u64, usize> = HashMap::new();
    for (i, &n) in rpo.iter().enumerate() {
        rpo_idx.insert(n, i);
    }

    let mut idom: HashMap<u64, u64> = HashMap::new();
    idom.insert(entry, entry);

    let intersect = |mut b1: u64, mut b2: u64, idom: &HashMap<u64, u64>| -> u64 {
        let mut guard = 0;
        while b1 != b2 && guard < rpo.len() * 2 + 4 {
            guard += 1;
            while rpo_idx.get(&b1).copied().unwrap_or(usize::MAX)
                > rpo_idx.get(&b2).copied().unwrap_or(usize::MAX)
            {
                b1 = match idom.get(&b1) {
                    Some(&p) if p != b1 => p,
                    _ => return entry,
                };
            }
            while rpo_idx.get(&b2).copied().unwrap_or(usize::MAX)
                > rpo_idx.get(&b1).copied().unwrap_or(usize::MAX)
            {
                b2 = match idom.get(&b2) {
                    Some(&p) if p != b2 => p,
                    _ => return entry,
                };
            }
        }
        b1
    };

    let mut changed = true;
    while changed {
        changed = false;
        for &b in rpo {
            if b == entry {
                continue;
            }
            let Some(ps) = preds.get(&b) else { continue };
            let mut new_idom: Option<u64> = None;
            for &p in ps {
                if idom.contains_key(&p) {
                    new_idom = Some(match new_idom {
                        None => p,
                        Some(cur) => intersect(p, cur, &idom),
                    });
                }
            }
            if let Some(ni) = new_idom {
                if idom.get(&b).copied() != Some(ni) {
                    idom.insert(b, ni);
                    changed = true;
                }
            }
        }
    }
    idom
}

/// Computes immediate post-dominators using a reversed CFG rooted at `VIRTUAL_EXIT`.
fn compute_ipdom(func: &IrFunction, rpo: &[u64]) -> HashMap<u64, u64> {
    let mut rev_succs: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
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

    // Reverse RPO from VIRTUAL_EXIT
    let mut visited = BTreeSet::new();
    let mut post = Vec::new();
    fn dfs_rev(
        u: u64,
        rev_succs: &BTreeMap<u64, Vec<u64>>,
        visited: &mut BTreeSet<u64>,
        post: &mut Vec<u64>,
    ) {
        if !visited.insert(u) {
            return;
        }
        if let Some(ns) = rev_succs.get(&u) {
            for &n in ns {
                dfs_rev(n, rev_succs, visited, post);
            }
        }
        post.push(u);
    }
    dfs_rev(VIRTUAL_EXIT, &rev_succs, &mut visited, &mut post);
    // Attach any infinite-loop nodes that couldn't reach VIRTUAL_EXIT
    for &n in rpo.iter().rev() {
        if !visited.contains(&n) {
            rev_succs.entry(VIRTUAL_EXIT).or_default().push(n);
            rev_preds.entry(n).or_default().push(VIRTUAL_EXIT);
            dfs_rev(n, &rev_succs, &mut visited, &mut post);
        }
    }
    post.reverse();

    compute_idom(VIRTUAL_EXIT, &post, &rev_preds)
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
                    if entry.body.insert(node) {
                        if let Some(ps) = preds.get(&node) {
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
