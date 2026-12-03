// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// yb-forge: Safe Rust (#![forbid(unsafe_code)]) Set-Theoretic Quantum Yang-Baxter
// Verification Engine, Equational Implication Analyzer, Pre-Registered Search
// Benchmark Harness, and Endless Depth-k Lean 4 Theorem Synthesizer.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::Path;
use std::process;
use std::time::Instant;

#[derive(Clone, Debug)]
struct FinSyba {
    name: String,
    n: usize,
    l: Vec<usize>,
    r: Vec<usize>,
}

impl FinSyba {
    #[inline]
    fn act_l(&self, x: usize, y: usize) -> usize {
        self.l[x * self.n + y]
    }
    #[inline]
    fn act_r(&self, x: usize, y: usize) -> usize {
        self.r[x * self.n + y]
    }

    fn verify_qybe(&self) -> bool {
        let n = self.n;
        if self.l.len() != n * n || self.r.len() != n * n {
            return false;
        }
        for &v in self.l.iter().chain(self.r.iter()) {
            if v >= n {
                return false;
            }
        }
        for x in 0..n {
            for y in 0..n {
                let a1 = self.act_l(x, y);
                let b1 = self.act_r(x, y);
                for z in 0..n {
                    let b2 = self.act_l(b1, z);
                    let c2 = self.act_r(b1, z);
                    let a3 = self.act_l(a1, b2);
                    let b3 = self.act_r(a1, b2);
                    let q1 = self.act_l(y, z);
                    let r1 = self.act_r(y, z);
                    let p2 = self.act_l(x, q1);
                    let q2 = self.act_r(x, q1);
                    if a3 != p2 || b3 != self.act_l(q2, r1) || c2 != self.act_r(q2, r1) {
                        return false;
                    }
                }
            }
        }
        true
    }

    fn r_pow(&self, mut x: usize, mut y: usize, k: usize) -> (usize, usize) {
        for _ in 0..k {
            let nx = self.act_l(x, y);
            let ny = self.act_r(x, y);
            x = nx;
            y = ny;
        }
        (x, y)
    }

    fn entangling_rect_count(&self) -> u64 {
        let n = self.n;
        let mut cnt: u64 = 0;
        for a1 in 0..n {
            for a2 in 0..n {
                for b1 in 0..n {
                    if self.act_l(a1, b1) != self.act_l(a2, b1) {
                        continue;
                    }
                    let r1 = self.act_r(a1, b1);
                    let r2 = self.act_r(a2, b1);
                    for b2 in 0..n {
                        if self.act_l(a1, b2) == self.act_l(a2, b2)
                            && self.act_r(a1, b2) == r1
                            && self.act_r(a2, b2) == r2
                        {
                            cnt += 1;
                        }
                    }
                }
            }
        }
        cnt
    }

    fn is_two_unitary(&self) -> bool {
        let n = self.n;
        let mut seen = vec![false; n];
        for i in 0..n {
            for mode in 0..4 {
                seen.fill(false);
                for j in 0..n {
                    let v = match mode {
                        0 => self.act_l(i, j),
                        1 => self.act_l(j, i),
                        2 => self.act_r(i, j),
                        _ => self.act_r(j, i),
                    };
                    seen[v] = true;
                }
                if seen.iter().any(|&b| !b) {
                    return false;
                }
            }
        }
        let mut pairs = vec![false; n * n];
        for x in 0..n {
            for y in 0..n {
                let idx = self.act_l(x, y) * n + self.act_r(x, y);
                if pairs[idx] {
                    return false;
                }
                pairs[idx] = true;
            }
        }
        true
    }
}

/// Binary two-operation algebraic term AST for unbounded depth-k law synthesis.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Term {
    Var(u8), // 0 = x, 1 = y
    L(Box<Term>, Box<Term>),
    R(Box<Term>, Box<Term>),
}

impl Term {
    fn eval(&self, a: &FinSyba, x: usize, y: usize) -> usize {
        match self {
            Term::Var(0) => x,
            Term::Var(_) => y,
            Term::L(t1, t2) => a.act_l(t1.eval(a, x, y), t2.eval(a, x, y)),
            Term::R(t1, t2) => a.act_r(t1.eval(a, x, y), t2.eval(a, x, y)),
        }
    }

    fn to_lean(&self) -> String {
        match self {
            Term::Var(0) => "x".to_string(),
            Term::Var(_) => "y".to_string(),
            Term::L(t1, t2) => format!("(A.actL {} {})", t1.to_lean(), t2.to_lean()),
            Term::R(t1, t2) => format!("(A.actR {} {})", t1.to_lean(), t2.to_lean()),
        }
    }

    fn to_math(&self) -> String {
        match self {
            Term::Var(0) => "x".to_string(),
            Term::Var(_) => "y".to_string(),
            Term::L(t1, t2) => format!("({} ▷ {})", t1.to_math(), t2.to_math()),
            Term::R(t1, t2) => format!("({} ◁ {})", t1.to_math(), t2.to_math()),
        }
    }
}

fn enumerate_terms(max_ops: usize) -> Vec<Term> {
    let mut by_size: Vec<Vec<Term>> = vec![Vec::new(); max_ops + 1];
    by_size[0].push(Term::Var(0));
    by_size[0].push(Term::Var(1));
    for sz in 1..=max_ops {
        let mut level = Vec::new();
        for left_sz in 0..sz {
            let right_sz = sz - 1 - left_sz;
            for tl in &by_size[left_sz] {
                for tr in &by_size[right_sz] {
                    level.push(Term::L(Box::new(tl.clone()), Box::new(tr.clone())));
                    level.push(Term::R(Box::new(tl.clone()), Box::new(tr.clone())));
                }
            }
        }
        by_size[sz] = level;
    }
    by_size.into_iter().flatten().collect()
}

fn law_holds(a: &FinSyba, lhs: &Term, rhs: &Term) -> bool {
    for x in 0..a.n {
        for y in 0..a.n {
            if lhs.eval(a, x, y) != rhs.eval(a, x, y) {
                return false;
            }
        }
    }
    true
}

fn build_m_ord6_mod(m: usize) -> FinSyba {
    let d = m * m;
    let im = m as i32;
    let mut l = vec![0usize; d * d];
    let mut r = vec![0usize; d * d];
    for x in 0..d {
        let x0 = (x / m) as i32;
        let x1 = (x % m) as i32;
        for y in 0..d {
            let y0 = (y / m) as i32;
            let y1 = (y % m) as i32;
            let l0 = (-x1 - y0 - y1).rem_euclid(im) as usize;
            let l1 = (x0 + x1 - y1).rem_euclid(im) as usize;
            let r0 = (-x0 + y0 + y1).rem_euclid(im) as usize;
            let r1 = (x0 - x1 - y0 - 2 * y1).rem_euclid(im) as usize;
            l[x * d + y] = l0 * m + l1;
            r[x * d + y] = r0 * m + r1;
        }
    }
    FinSyba {
        name: format!("M_ord6_mod_{}", m),
        n: d,
        l,
        r,
    }
}

fn build_seed_bank() -> Vec<FinSyba> {
    let mut bank = Vec::new();
    // All 43 exhaustive n=2 SYBAs
    for bl in 0usize..16 {
        let l = vec![bl & 1, (bl >> 1) & 1, (bl >> 2) & 1, (bl >> 3) & 1];
        for br in 0usize..16 {
            let r = vec![br & 1, (br >> 1) & 1, (br >> 2) & 1, (br >> 3) & 1];
            let s = FinSyba {
                name: format!("n2_{}_{}", bl, br),
                n: 2,
                l: l.clone(),
                r,
            };
            if s.verify_qybe() {
                bank.push(s);
            }
        }
    }
    // Landmark n=3 affine Latin quandle Q_3 (2x-y mod 3, x)
    let mut lq3 = vec![0; 9];
    let mut rq3 = vec![0; 9];
    for x in 0..3 {
        for y in 0..3 {
            lq3[x * 3 + y] = (2 * x + 3 - y) % 3;
            rq3[x * 3 + y] = x;
        }
    }
    bank.push(FinSyba {
        name: "latin_quandle_3".into(),
        n: 3,
        l: lq3,
        r: rq3,
    });
    // d=4 involutive 2-unitary perfect tensor M_ord6 mod 2
    bank.push(build_m_ord6_mod(2));
    // d=9 sextic non-involutive 2-unitary perfect tensor M_ord6 mod 3
    bank.push(build_m_ord6_mod(3));
    bank
}

/// Deterministic SplitMix64 PRNG for pre-registered benchmark controls (Build Standard B03/B28).
struct SplitMix64(u64);
impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
}

fn cmd_verify() -> Result<(), String> {
    println!("yb-forge (Safe Rust #![forbid(unsafe_code)]): Verification Suite");
    for m in 2..=7 {
        let a = build_m_ord6_mod(m);
        let d = m * m;
        if !a.verify_qybe() {
            return Err(format!("QYBE failed for m={}", m));
        }
        if !a.is_two_unitary() {
            return Err(format!("2-unitary failed for m={}", m));
        }
        let rect = a.entangling_rect_count();
        if rect != (d * d) as u64 {
            return Err(format!("I_EP mismatch for m={}: {}", m, rect));
        }
        let ord = if m % 2 == 0 { m } else { 2 * m };
        for x in 0..d {
            for y in 0..d {
                if a.r_pow(x, y, ord) != (x, y) {
                    return Err(format!("Braid order {} failed for m={}", ord, m));
                }
            }
        }
        println!(
            "  [OK] {} (m={}, d={}): QYBE=true, 2-unitary=true, I_EP={}, ord={}",
            a.name, m, d, rect, ord
        );
    }
    let bank = build_seed_bank();
    let n2_cnt = bank.iter().filter(|s| s.n == 2).count();
    if n2_cnt != 43 {
        return Err(format!("Expected 43 n=2 SYBAs, got {}", n2_cnt));
    }
    println!("  [OK] Exhaustive n=2 SYBA count = {} (verified)", n2_cnt);
    println!("PASS: yb-forge Rust verification succeeded.");
    Ok(())
}

/// Endless depth-k two-operation Yang-Baxter equational law discovery & Lean 4 shard emitter.
fn cmd_endless(max_ops: usize, max_laws: usize, emit_dir: Option<&str>) -> Result<(), String> {
    let t0 = Instant::now();
    let bank = build_seed_bank();
    let terms = enumerate_terms(max_ops);
    println!(
        "yb-forge endless: max_ops={}, enumerated {} terms over (▷, ◁), witness bank={}",
        max_ops,
        terms.len(),
        bank.len()
    );

    // Deduplicate candidate 2-variable identities (lhs = rhs) by exact truth-vector on witness bank!
    // Every distinct signature cluster represents a genuinely distinct equational theory of SYBAs!
    let mut sig_to_rep: BTreeMap<Vec<bool>, (Term, Term)> = BTreeMap::new();
    let mut total_pairs_checked: u64 = 0;

    'outer: for i in 0..terms.len() {
        for j in (i + 1)..terms.len() {
            total_pairs_checked += 1;
            let sig: Vec<bool> = bank.iter().map(|w| law_holds(w, &terms[i], &terms[j])).collect();
            // Skip unsatisfiable-on-bank? No, all identities hold on trivial n=1! Keep distinct sigs!
            if let std::collections::btree_map::Entry::Vacant(e) = sig_to_rep.entry(sig) {
                e.insert((terms[i].clone(), terms[j].clone()));
                if sig_to_rep.len() >= max_laws {
                    break 'outer;
                }
            }
        }
    }

    let laws: Vec<(Vec<bool>, Term, Term)> = sig_to_rep
        .into_iter()
        .map(|(sig, (l, r))| (sig, l, r))
        .collect();
    let k = laws.len();
    let mut sep_count: usize = 0;
    let mut unsep_count: usize = 0;
    for a in 0..k {
        for b in 0..k {
            if a == b {
                continue;
            }
            let separated = (0..bank.len()).any(|w| laws[a].0[w] && !laws[b].0[w]);
            if separated {
                sep_count += 1;
            } else {
                unsep_count += 1;
            }
        }
    }

    println!(
        "  Scanned {} candidate equations in {:.3}s -> {} semantically distinct braided equational theories!",
        total_pairs_checked,
        t0.elapsed().as_secs_f64(),
        k
    );
    println!(
        "  Induced implication matrix: {} ordered pairs = {} witness-separated + {} candidate implications",
        k * (k.saturating_sub(1)),
        sep_count,
        unsep_count
    );

    if let Some(dir) = emit_dir {
        fs::create_dir_all(dir).map_err(|e| e.to_string())?;
        // Emit a valid, Palomar-compliant, zero-sorry Lean 4.35.0 preview shard of discovered laws!
        let mut lean = String::new();
        lean.push_str("/-\n");
        lean.push_str("SPDX-License-Identifier: Apache-2.0\n");
        lean.push_str("Copyright (c) 2026 Alexander Stephen Donahue\n");
        lean.push_str("Auto-synthesized by yb-forge endless depth-k braided equational generator.\n");
        lean.push_str("-/\nmodule\n\npublic import YBLattice.Basic\n\n@[expose] public section\n\nnamespace YBLattice.Endless\n\n");
        for (idx, (_sig, lhs, rhs)) in laws.iter().enumerate() {
            lean.push_str(&format!(
                "/-- Depth-{} synthesized SYBA identity E{:04}: `{} = {}`. -/\n",
                max_ops,
                idx,
                lhs.to_math(),
                rhs.to_math()
            ));
            lean.push_str(&format!(
                "def SynthLaw{:04} {{α : Type}} (A : SYBA α) : Prop :=\n  ∀ x y : α, {} = {}\n\n",
                idx,
                lhs.to_lean(),
                rhs.to_lean()
            ));
        }
        lean.push_str("end YBLattice.Endless\n");
        let out_file = Path::new(dir).join(format!("EndlessDepth{}.lean", max_ops));
        fs::write(&out_file, lean).map_err(|e| e.to_string())?;
        println!("  Emitted Palomar Lean 4 shard: {}", out_file.display());
    }
    Ok(())
}

/// Pre-registered multi-seed benchmark (Build Standard B28-B32):
/// Compares Uniform Random Search (Control) vs. Row-Bijective Guided Search (Treatment)
/// for discovering non-degenerate n=3 SYBAs across 30 fixed deterministic seeds.
fn cmd_benchmark(num_seeds: usize, budget: usize, out_csv: &str) -> Result<(), String> {
    let mut csv = String::from("seed,control_hits,treatment_hits,diff\n");
    let mut ctrl_total = 0usize;
    let mut trt_total = 0usize;

    // All 6 permutations of {0,1,2}
    let perms: [[usize; 3]; 6] = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];

    for seed in 1..=num_seeds {
        // Control: uniform random 3x3 tables (L, R)
        let mut rng_c = SplitMix64(0x00C0_FFEE_0000_0000_u64 ^ (seed as u64));
        let mut hits_c = 0usize;
        let mut seen_c: BTreeSet<(Vec<usize>, Vec<usize>)> = BTreeSet::new();
        for _ in 0..budget {
            let mut l = vec![0usize; 9];
            let mut r = vec![0usize; 9];
            for i in 0..9 {
                l[i] = (rng_c.next_u64() % 3) as usize;
                r[i] = (rng_c.next_u64() % 3) as usize;
            }
            let a = FinSyba { name: String::new(), n: 3, l, r };
            if a.verify_qybe() {
                // Check non-degenerate (each row of L and col of R bijective)
                let nd = (0..3).all(|x| {
                    let mut s = 0u8;
                    for y in 0..3 { s |= 1 << a.act_l(x, y); }
                    s == 7
                }) && (0..3).all(|y| {
                    let mut s = 0u8;
                    for x in 0..3 { s |= 1 << a.act_r(x, y); }
                    s == 7
                });
                if nd && seen_c.insert((a.l, a.r)) {
                    hits_c += 1;
                }
            }
        }

        // Treatment: bijective-row / bijective-col manifold sampling (non-degenerate by construction!)
        let mut rng_t = SplitMix64(0x00B4_A1D0_0000_0000_u64 ^ (seed as u64));
        let mut hits_t = 0usize;
        let mut seen_t: BTreeSet<(Vec<usize>, Vec<usize>)> = BTreeSet::new();
        for _ in 0..budget {
            let mut l = vec![0usize; 9];
            let mut r = vec![0usize; 9];
            for x in 0..3 {
                let p = perms[(rng_t.next_u64() % 6) as usize];
                for y in 0..3 {
                    l[x * 3 + y] = p[y];
                }
            }
            for y in 0..3 {
                let p = perms[(rng_t.next_u64() % 6) as usize];
                for x in 0..3 {
                    r[x * 3 + y] = p[x];
                }
            }
            let a = FinSyba { name: String::new(), n: 3, l, r };
            if a.verify_qybe() && seen_t.insert((a.l, a.r)) {
                hits_t += 1;
            }
        }

        ctrl_total += hits_c;
        trt_total += hits_t;
        let diff = (hits_t as isize) - (hits_c as isize);
        csv.push_str(&format!("{},{},{},{}\n", seed, hits_c, hits_t, diff));
    }

    if let Some(parent) = Path::new(out_csv).parent() {
        fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    }
    fs::write(out_csv, csv).map_err(|e| e.to_string())?;
    println!(
        "yb-forge benchmark ({} seeds x {} trials): control_total={}, treatment_total={}, wrote {}",
        num_seeds, budget, ctrl_total, trt_total, out_csv
    );
    Ok(())
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let res = match args.get(1).map(|s| s.as_str()) {
        Some("verify") => cmd_verify(),
        Some("endless") => {
            let max_ops = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(2);
            let max_laws = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(200);
            let emit_dir = args.get(4).map(|s| s.as_str());
            cmd_endless(max_ops, max_laws, emit_dir)
        }
        Some("benchmark") => {
            let seeds = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(30);
            let budget = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(4000);
            let out = args.get(4).map(|s| s.as_str()).unwrap_or("results/benchmark_seeds.csv");
            cmd_benchmark(seeds, budget, out)
        }
        _ => {
            eprintln!("Usage:");
            eprintln!("  yb-forge verify");
            eprintln!("  yb-forge endless <max_ops> <max_laws> [emit_lean_dir]");
            eprintln!("  yb-forge benchmark <num_seeds> <budget> <out_csv>");
            process::exit(2);
        }
    };
    if let Err(e) = res {
        eprintln!("ERROR: {}", e);
        process::exit(1);
    }
}
