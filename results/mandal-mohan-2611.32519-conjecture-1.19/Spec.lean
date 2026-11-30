/-!
Source: Sagar Mandal and Mohan, "Integral Means of Fibonacci Numbers: Divisibility, Density, and Arithmetic
Structure", arXiv:2611.32519v1, Conjecture 1.19:
  Let k ≥ 3. Then  n^k / (1/F_1^k + 1/F_2^k + ⋯ + 1/F_n^k) ∈ ℕ  if and only if n = 1, 2.
(The authors proved the cases k = 1, 2 by a 2-adic method and checked k = 3, 4, 5 for n ≤ 10^4.)

Encoding (exact, no rationals): with L = ∏_{i=1}^n F_i^k and S = Σ_{i=1}^n L / F_i^k (an integer, since
F_i^k ∣ L), the harmonic sum is S / L, so n^k / (S/L) = n^k L / S, which is a natural number iff S ∣ n^k L.
For n ≥ 1 all F_i ≥ 1, so S > 0. `main` states the conjecture for every n ≥ 1.
-/

namespace OMA.S_arxiv_2611_32519

/-- Fibonacci numbers, `fib 0 = 0`, `fib 1 = 1`. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

/-- `L n k = ∏_{i=1}^n F_i^k`. -/
def L : Nat → Nat → Nat
  | 0, _ => 1
  | n + 1, k => L n k * fib (n + 1) ^ k

/-- `S n k = Σ_{i=1}^n L n k / F_i^k`, so that `Σ 1/F_i^k = S n k / L n k`. -/
def S (n k : Nat) : Nat := ((List.range n).map fun i => L n k / fib (i + 1) ^ k).sum

theorem main : ∀ k : Nat, 3 ≤ k → ∀ n : Nat, 1 ≤ n →
    (S n k ∣ n ^ k * L n k ↔ (n = 1 ∨ n = 2)) := by
  sorry

end OMA.S_arxiv_2611_32519
