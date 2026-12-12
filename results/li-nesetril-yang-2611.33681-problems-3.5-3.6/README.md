# Forests refute two problems on directed generalized coloring numbers

**Counterexample** · Verified 2026-11-29 · Thomas Bunton

Every orientation of a tree is acyclic, so its one-sided directed coloring numbers are 1, while a directed path
sees the full undirected weak reachability of the path. The path on four vertices answers Problem 3.6 negatively,
and no function bounds wcol_k by wcol+_k.

[PDF](paper.pdf) · [Lean spec](Spec.lean) · [Lean proof](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original questions by Wenwen Li, Jaroslav Nešetřil and Daqing Yang in
[Generalized oriented chromatic numbers and directed generalized coloring numbers of graphs](https://arxiv.org/abs/2611.33681)
(Section 3, Problems 3.5 and 3.6).

## Results

1. **Problem 3.6: No.** For every k ≥ 2, the path P4 has col→_k = 2 and wcol→_k = 3, but every orientation has
   wcol→⁺_k = 1 ≠ ⌈3/2⌉.
2. **Problem 3.5, weak part: No.** wcol→_2(P4) = 3 > 2·wcol→⁺_2(P4), and no function g satisfies
   wcol→_k(G) ≤ g(wcol→⁺_k(G)) for all G and k.
3. **Problem 3.5, strong part: partial.** col→_1(G) ≤ 2·col→⁺_1(G) for every graph, with 2 sharp (K_n, n odd).
   The case k ≥ 2 remains open.

## Exact statement (Lean)

```lean
theorem main : ¬ ∀ (n : Nat) (adj : Fin n → Fin n → Bool), IsSimple adj →
    ∀ k, 1 ≤ k → ∀ c w, GraphValue 2 adj k c → GraphValue 3 adj k w →
      ∃ arc, IsOrientation adj arc ∧ HasValue 0 arc k ((c + 1) / 2) ∧ HasValue 1 arc k ((w + 1) / 2)
```

## Verification

Lean 4.33.1 accepted the proof using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Revised 2026-12-12: `expandM`, `WM` and `SM` are now marked `noncomputable`, so the harness's own comparator
accepts the proof instead of rejecting the compiler's unsafe `expandM._unsafe_rec` auxiliary. The original
proof was already kernel-valid and this changes nothing in substance; see [the verification record](verification.txt).

The kernel verifies result 1 for k = 2. The independent checker recomputes every parameter from enumerated
directed paths for P4 (k = 2, 3), the tree-depth values used in result 2, result 3 on small graphs and its
sharpness at K5. Result 1 for general k, result 2(ii) and result 3 are proved in the paper by hand.
See [the verification record](verification.txt).

## Reproduce

Place `Spec.lean` in a Lean project pinned to Lean 4.33.1 and Mathlib `0df444a`, as module
`OMAStatements.S_arxiv_2611_33681`, then

```sh
lake env lean Proof.lean
python3 verify.py
```

`lake env lean Proof.lean` should exit 0; append `#print axioms OMA.solution` to the file to see the axiom
list. With `-DwarningAsError=true` Mathlib's style linters turn warnings into errors on this toolchain.

Search, formalisation and drafting assisted by Claude Opus 5.5 (Anthropic). Not peer reviewed.
[Return to the catalog](../../README.md).
