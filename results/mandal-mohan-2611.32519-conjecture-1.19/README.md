# Integral harmonic means of Fibonacci powers: a proof of the Mandal–Mohan conjecture

**Proof** · Verified 2026-11-30 · Thomas Bunton

For k ≥ 3, n^k divided by 1/F₁^k + ⋯ + 1/Fₙ^k is an integer only for n = 1, 2. The authors' 2-adic argument
for k = 1, 2 needs Σ F_i^{-k} ≥ (3/2)^k, which fails for k ≥ 3. A second, 3-adic deficit supplies a factor 3^k
and closes the gap for every k; n = 3, 4, 5 are settled by congruences.

[PDF](paper.pdf) · [Lean spec](Spec.lean) · [Lean proof](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original conjecture by Sagar Mandal and Mohan in
[Integral Means of Fibonacci Numbers: Divisibility, Density, and Arithmetic Structure](https://arxiv.org/abs/2611.32519)
(Conjecture 1.19).

## Results

1. **Conjecture 1.19: true.** For every k ≥ 3 and n ≥ 1, n^k / Σ_{i≤n} F_i^{-k} ∈ ℕ if and only if n ∈ {1, 2}.
2. **All k ≥ 1.** The quotient is an integer exactly for n ∈ {1, 2}, and for n = 3 when k = 2 (9 / (1 + 1 + 1/4) = 4).
   This recovers Theorem 1.18 of the source.

Key steps, with S = L·Σ F_i^{-k} and L = ∏ F_i^k: if 6·2^t ≤ n < 12·2^t and 4·3^s ≤ n < 12·3^s, then
ν₂(S) = ν₂(L) − k(t+3) and ν₃(S) = ν₃(L) − k(s+1). An integral quotient Q = n^k L / S is then divisible by
2^{k(t+3)}·3^k > (2n)^k, while S > 2L forces Q < n^k / 2.

## Exact statement (Lean)

```lean
theorem main : ∀ k : Nat, 3 ≤ k → ∀ n : Nat, 1 ≤ n →
    (S n k ∣ n ^ k * L n k ↔ (n = 1 ∨ n = 2))
```

where `fib` is the Fibonacci recursion on `Nat`, `L n k = ∏_{i=1}^n fib i ^ k` and
`S n k = Σ_{i=1}^n L n k / fib i ^ k`, so that Σ F_i^{-k} = S / L exactly.

## Verification

Lean 4.33.1 accepted the proof using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The kernel verifies result 1 in full (every k ≥ 3, every n ≥ 1), including the 2-adic and 3-adic valuation
facts, which are proved from scratch. Result 2 for k = 1, 2 is proved in the paper by hand. The independent
checker confirms result 1 for 3 ≤ k ≤ 8, n ≤ 500, result 2 for k = 1, 2, n ≤ 500, and both valuation
identities for 6 ≤ n ≤ 300. See [the verification record](verification.txt).

## Reproduce

Place `Spec.lean` in a Lean project pinned to Lean 4.33.1 and Mathlib `0df444a`, as module
`OMAStatements.S_arxiv_2611_32519`, then

```sh
lake env lean Proof.lean
python3 verify.py
```

Search, formalisation and drafting assisted by Claude Opus 5.5 (Anthropic). Not peer reviewed.
[Return to the catalog](../../README.md).
