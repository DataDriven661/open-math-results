import Mathlib.Tactic
import OMAStatements.S_arxiv_2611_32519
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.Padics.PadicVal.Basic

-- Verified from w1-1-primary_proof_attempt (primary_proof_attempt)
section _Lib_w1_1_primary_proof_attempt
namespace OMA.S_arxiv_2611_32519

lemma arx32519_fib_one : fib 1 = 1 := rfl

lemma arx32519_fib_two : fib 2 = 1 := rfl

lemma arx32519_L_one (k : Nat) : L 1 k = 1 := by
  show L 0 k * fib 1 ^ k = 1
  simp [L, arx32519_fib_one]

lemma arx32519_L_two (k : Nat) : L 2 k = 1 := by
  show L 1 k * fib 2 ^ k = 1
  rw [arx32519_L_one, arx32519_fib_two]
  simp

lemma arx32519_S_one (k : Nat) : S 1 k = 1 := by
  simp [S, arx32519_L_one, arx32519_fib_one]

lemma arx32519_S_two (k : Nat) : S 2 k = 2 := by
  simp [S, List.range_succ, arx32519_L_two, arx32519_fib_one, arx32519_fib_two]

/-- The easy direction: n = 1, 2 always satisfy the divisibility (k ≥ 1). -/
theorem arx32519_if_direction (k : Nat) (hk : 1 ≤ k) (n : Nat) (h : n = 1 ∨ n = 2) :
    S n k ∣ n ^ k * L n k := by
  rcases h with rfl | rfl
  · rw [arx32519_S_one]
    exact one_dvd _
  · rw [arx32519_S_two, arx32519_L_two, mul_one]
    exact dvd_pow_self 2 (by omega)

end OMA.S_arxiv_2611_32519
end _Lib_w1_1_primary_proof_attempt

-- Verified from w2-2-valuation_isolation_bridge (valuation_isolation_bridge)
section _Lib_w2_2_valuation_isolation_bridge
namespace OMA.S_arxiv_2611_32519

lemma arx32519_vb_L_succ (n k : Nat) : L (n + 1) k = L n k * fib (n + 1) ^ k := rfl

lemma arx32519_vb_L_eq_prod (n k : Nat) :
    L n k = ∏ i ∈ Finset.range n, fib (i + 1) ^ k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.prod_range_succ, ← ih]; rfl

lemma arx32519_vb_fib_pow_dvd_L (k : Nat) : ∀ n i, i < n → fib (i + 1) ^ k ∣ L n k := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [arx32519_vb_L_succ]
    by_cases h : i < n
    · exact Dvd.dvd.mul_right (ih i h) _
    · have h' : i = n := by omega
      rw [h']
      exact dvd_mul_left _ _

lemma arx32519_vb_div_mul (n k i : Nat) (hi : i < n) :
    L n k / fib (i + 1) ^ k * fib (i + 1) ^ k = L n k :=
  Nat.div_mul_cancel (arx32519_vb_fib_pow_dvd_L k n i hi)

lemma arx32519_vb_fib_eq : ∀ n, fib n = Nat.fib n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    show fib n + fib (n + 1) = Nat.fib (n + 2)
    rw [Nat.fib_add_two, arx32519_vb_fib_eq n, arx32519_vb_fib_eq (n + 1)]

lemma arx32519_vb_list_sum_range (f : Nat → Nat) :
    ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

lemma arx32519_vb_S_eq_sum (n k : Nat) :
    S n k = ∑ i ∈ Finset.range n, L n k / fib (i + 1) ^ k :=
  arx32519_vb_list_sum_range (fun i => L n k / fib (i + 1) ^ k) n

lemma arx32519_vb_isolated_not_dvd {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Nat)
    (m : ι) (hms : m ∈ s) (q : Nat) (hm : ¬ q ∣ f m)
    (ho : ∀ j ∈ s, j ≠ m → q ∣ f j) : ¬ q ∣ ∑ j ∈ s, f j := by
  rw [← Finset.add_sum_erase s f hms]
  intro h
  have hrest : q ∣ ∑ j ∈ s.erase m, f j :=
    Finset.dvd_sum (fun j hj => ho j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
  rw [add_comm] at h
  exact hm ((Nat.dvd_add_right hrest).mp h)

lemma arx32519_vb_S_not_dvd (n k m q : Nat) (hm : m < n)
    (hqm : ¬ q ∣ L n k / fib (m + 1) ^ k)
    (hqo : ∀ j, j < n → j ≠ m → q ∣ L n k / fib (j + 1) ^ k) : ¬ q ∣ S n k := by
  rw [arx32519_vb_S_eq_sum]
  exact arx32519_vb_isolated_not_dvd (Finset.range n) _ m (Finset.mem_range.mpr hm) q hqm
    (fun j hj hne => hqo j (Finset.mem_range.mp hj) hne)

end OMA.S_arxiv_2611_32519
end _Lib_w2_2_valuation_isolation_bridge

-- Verified from w3-1-quotient_size_bridge (quotient_size_bridge)
section _Lib_w3_1_quotient_size_bridge
namespace OMA.S_arxiv_2611_32519

lemma arx32519_qb_L_succ (n k : Nat) : L (n + 1) k = L n k * fib (n + 1) ^ k := rfl

lemma arx32519_qb_fib_pow_dvd_L (k : Nat) : ∀ n i, i < n → fib (i + 1) ^ k ∣ L n k := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [arx32519_qb_L_succ]
    by_cases h : i < n
    · exact Dvd.dvd.mul_right (ih i h) _
    · have h' : i = n := by omega
      rw [h']
      exact dvd_mul_left _ _

lemma arx32519_qb_fib_eq : ∀ n, fib n = Nat.fib n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    show fib n + fib (n + 1) = Nat.fib (n + 2)
    rw [Nat.fib_add_two, arx32519_qb_fib_eq n, arx32519_qb_fib_eq (n + 1)]

lemma arx32519_qb_list_sum_range (f : Nat → Nat) :
    ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

lemma arx32519_qb_S_eq_sum (n k : Nat) :
    S n k = ∑ i ∈ Finset.range n, L n k / fib (i + 1) ^ k :=
  arx32519_qb_list_sum_range (fun i => L n k / fib (i + 1) ^ k) n

lemma arx32519_qb_L_pos (n k : Nat) : 0 < L n k := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    rw [arx32519_qb_L_succ]
    have hf : 0 < fib (n + 1) := by
      rw [arx32519_qb_fib_eq]; exact Nat.fib_pos.mpr (by omega)
    exact Nat.mul_pos ih (pow_pos hf k)

lemma arx32519_qb_S_gt (n k : Nat) (hn : 3 ≤ n) : 2 * L n k < S n k := by
  have hL := arx32519_qb_L_pos n k
  have hd : fib (2 + 1) ^ k ∣ L n k := arx32519_qb_fib_pow_dvd_L k n 2 (by omega)
  have h3 : fib (2 + 1) = 2 := rfl
  rw [h3] at hd
  have hpos : 0 < L n k / 2 ^ k := Nat.div_pos (Nat.le_of_dvd hL hd) (by positivity)
  have hsub : ∑ i ∈ Finset.range 3, L n k / fib (i + 1) ^ k
      ≤ ∑ i ∈ Finset.range n, L n k / fib (i + 1) ^ k :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hn)
  have f1 : fib 1 = 1 := rfl
  have f2 : fib 2 = 1 := rfl
  have f3 : fib 3 = 2 := rfl
  have h3sum : ∑ i ∈ Finset.range 3, L n k / fib (i + 1) ^ k
      = L n k + L n k + L n k / 2 ^ k := by
    simp [Finset.sum_range_succ, f1, f2, f3]
  rw [arx32519_qb_S_eq_sum]
  generalize L n k / 2 ^ k = t at hpos h3sum
  generalize ∑ i ∈ Finset.range 3, L n k / fib (i + 1) ^ k = a at hsub h3sum
  omega

lemma arx32519_qb_q_small (n k : Nat) (hn : 3 ≤ n) (hdvd : S n k ∣ n ^ k * L n k) :
    2 * (n ^ k * L n k / S n k) < n ^ k := by
  have hS := arx32519_qb_S_gt n k hn
  have hL := arx32519_qb_L_pos n k
  have hSpos : 0 < S n k := by omega
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, Nat.mul_div_cancel_left q hSpos]
  have hnk : 0 < n ^ k := pow_pos (by omega) k
  have hprod : 0 < n ^ k * L n k := Nat.mul_pos hnk hL
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, mul_zero] at hq; exact absurd hq hprod.ne'
    · exact h
  by_contra hc
  push_neg at hc
  have h1 : n ^ k * L n k ≤ 2 * q * L n k := Nat.mul_le_mul_right _ hc
  have h2 : 2 * L n k * q < S n k * q := by nlinarith
  nlinarith

lemma arx32519_qb_q_val (n k p c : Nat) (hp : p.Prime) (hdvd : S n k ∣ n ^ k * L n k)
    (hv : padicValNat p (S n k) + c ≤ padicValNat p (L n k)) :
    p ^ c ∣ n ^ k * L n k / S n k := by
  haveI := Fact.mk hp
  obtain ⟨q, hq⟩ := hdvd
  rcases Nat.eq_zero_or_pos (S n k) with hS | hS
  · rw [hq, hS]; simp
  rw [hq, Nat.mul_div_cancel_left q hS]
  by_cases hq0 : q = 0
  · rw [hq0]; exact dvd_zero _
  have hL0 : L n k ≠ 0 := (arx32519_qb_L_pos n k).ne'
  have hS0 : S n k ≠ 0 := hS.ne'
  have hnk0 : n ^ k ≠ 0 := by
    intro h
    rw [h, zero_mul] at hq
    rcases Nat.mul_eq_zero.mp hq.symm with h' | h'
    · exact hS0 h'
    · exact hq0 h'
  have e := congrArg (padicValNat p) hq
  rw [padicValNat.mul hnk0 hL0, padicValNat.mul hS0 hq0] at e
  have hc : c ≤ padicValNat p q := by omega
  exact (pow_dvd_pow p hc).trans pow_padicValNat_dvd

lemma arx32519_qb_block_not_dvd {ι : Type*} [DecidableEq ι] (s T : Finset ι) (f : ι → Nat)
    (d : Nat) (hT : T ⊆ s) (ho : ∀ i ∈ s, i ∉ T → d ∣ f i)
    (hTn : ¬ d ∣ ∑ i ∈ T, f i) : ¬ d ∣ ∑ i ∈ s, f i := by
  rw [← Finset.sum_sdiff hT]
  intro h
  have hrest : d ∣ ∑ i ∈ s \ T, f i :=
    Finset.dvd_sum (fun i hi => ho i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2)
  exact hTn ((Nat.dvd_add_right hrest).mp h)

lemma arx32519_qb_S_block_not_dvd (n k d : Nat) (T : Finset Nat) (hT : T ⊆ Finset.range n)
    (ho : ∀ i, i < n → i ∉ T → d ∣ L n k / fib (i + 1) ^ k)
    (hTn : ¬ d ∣ ∑ i ∈ T, L n k / fib (i + 1) ^ k) : ¬ d ∣ S n k := by
  rw [arx32519_qb_S_eq_sum]
  exact arx32519_qb_block_not_dvd (Finset.range n) T _ d hT
    (fun i hi hiT => ho i (Finset.mem_range.mp hi) hiT) hTn

lemma arx32519_qb_final (k q V W n : Nat) (hk : 1 ≤ k) (hq : 0 < q)
    (hdvd : 2 ^ (k * V) * 3 ^ (k * W) ∣ q) (hW : 1 ≤ W) (hn : 2 * n < 3 * 2 ^ V)
    (hqn : 2 * q < n ^ k) : False := by
  have h1 : 2 ^ (k * V) * 3 ^ (k * W) ≤ q := Nat.le_of_dvd hq hdvd
  have hkW : k ≤ k * W := by nlinarith
  have h2 : 3 ^ k ≤ 3 ^ (k * W) := Nat.pow_le_pow_right (by norm_num) hkW
  have h3 : (2 * n) ^ k < (3 * 2 ^ V) ^ k := Nat.pow_lt_pow_left hn (by omega)
  have h4 : n ^ k ≤ (2 * n) ^ k := Nat.pow_le_pow_left (by omega) k
  have h5 : (3 * 2 ^ V) ^ k = 3 ^ k * 2 ^ (k * V) := by
    rw [mul_pow, ← pow_mul, mul_comm V k]
  have h6 : 3 ^ k * 2 ^ (k * V) ≤ 2 ^ (k * V) * 3 ^ (k * W) := by
    rw [mul_comm (3 ^ k)]; exact Nat.mul_le_mul_left _ h2
  have h7 : n ^ k < q := by
    calc n ^ k ≤ (2 * n) ^ k := h4
      _ < (3 * 2 ^ V) ^ k := h3
      _ = 3 ^ k * 2 ^ (k * V) := h5
      _ ≤ 2 ^ (k * V) * 3 ^ (k * W) := h6
      _ ≤ q := h1
  omega

end OMA.S_arxiv_2611_32519
end _Lib_w3_1_quotient_size_bridge

-- Verified from w3-2-fib_two_adic_rank (fib_two_adic_rank)
section _Lib_w3_2_fib_two_adic_rank
namespace OMA.Arx32519F2

lemma arx32519_f2_fib_add_three (j : Nat) :
    Nat.fib (j + 3) = 2 * Nat.fib (j + 1) + Nat.fib j := by
  have h1 : Nat.fib (j + 3) = Nat.fib (j + 1) + Nat.fib (j + 1 + 1) := Nat.fib_add_two
  have h2 : Nat.fib (j + 1 + 1) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two
  rw [h1, h2]; ring

lemma arx32519_f2_aux (j : Nat) :
    (Nat.fib j % 2 = 0 ↔ j % 3 = 0) ∧ (Nat.fib (j + 1) % 2 = 0 ↔ (j + 1) % 3 = 0) ∧
      (Nat.fib (j + 2) % 2 = 0 ↔ (j + 2) % 3 = 0) := by
  induction j with
  | zero =>
    have h0 : Nat.fib 0 = 0 := rfl
    have h1 : Nat.fib 1 = 1 := rfl
    have h2 : Nat.fib 2 = 1 := rfl
    show (Nat.fib 0 % 2 = 0 ↔ 0 % 3 = 0) ∧ (Nat.fib 1 % 2 = 0 ↔ 1 % 3 = 0) ∧
      (Nat.fib 2 % 2 = 0 ↔ 2 % 3 = 0)
    rw [h0, h1, h2]
    decide
  | succ j ih =>
    obtain ⟨a, b, c⟩ := ih
    refine ⟨b, c, ?_⟩
    have e1 : Nat.fib (j + 1 + 2) % 2 = Nat.fib j % 2 := by
      show Nat.fib (j + 3) % 2 = Nat.fib j % 2
      rw [arx32519_f2_fib_add_three]; omega
    have e2 : (j + 1 + 2) % 3 = j % 3 := by omega
    rw [e1, e2]
    exact a

theorem arx32519_f2_two_dvd_fib_iff (j : Nat) : 2 ∣ Nat.fib j ↔ 3 ∣ j := by
  simp only [Nat.dvd_iff_mod_eq_zero]
  exact (arx32519_f2_aux j).1

lemma arx32519_f2_step (m t : Nat) (h1 : 2 ^ (t + 3) ∣ Nat.fib m)
    (h2 : ¬ 2 ^ (t + 4) ∣ Nat.fib m) (h3 : Nat.fib (m + 1) % 4 = 1) :
    2 ^ (t + 4) ∣ Nat.fib (2 * m) ∧ ¬ 2 ^ (t + 5) ∣ Nat.fib (2 * m) ∧
      Nat.fib (2 * m + 1) % 4 = 1 := by
  obtain ⟨c, hc⟩ := h1
  have hcodd : c % 2 = 1 := by
    by_contra hc'
    obtain ⟨e, he⟩ : ∃ e, c = 2 * e := ⟨c / 2, by omega⟩
    subst he
    exact h2 ⟨e, by rw [hc]; ring⟩
  have hab : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_mono (Nat.le_succ m)
  obtain ⟨y, hy⟩ : ∃ y, y = 2 ^ t * c := ⟨_, rfl⟩
  have hx : Nat.fib m = 8 * y := by rw [hc, hy]; ring
  obtain ⟨d, hd⟩ : ∃ d, d = Nat.fib (m + 1) - 4 * y := ⟨_, rfl⟩
  have h2d : 2 * Nat.fib (m + 1) - Nat.fib m = 2 * d := by omega
  have hdodd : d % 2 = 1 := by omega
  have hF : Nat.fib (2 * m) = 2 ^ (t + 4) * (c * d) := by
    rw [Nat.fib_two_mul, h2d, hc]; ring
  refine ⟨⟨c * d, hF⟩, ?_, ?_⟩
  · intro h
    have e5 : (2 : Nat) ^ (t + 5) = 2 ^ (t + 4) * 2 := by ring
    rw [hF, e5] at h
    have h' : 2 ∣ c * d := (Nat.mul_dvd_mul_iff_left (by positivity)).mp h
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h' with h'' | h'' <;> omega
  · rw [Nat.fib_two_mul_add_one]
    obtain ⟨q, hq⟩ : ∃ q, Nat.fib (m + 1) = 4 * q + 1 := ⟨Nat.fib (m + 1) / 4, by omega⟩
    rw [hq, hx]
    have key : (4 * q + 1) ^ 2 + (8 * y) ^ 2 = 4 * (4 * q ^ 2 + 2 * q + 16 * y ^ 2) + 1 := by ring
    rw [key]; omega

theorem arx32519_f2_pow_main (t : Nat) :
    2 ^ (t + 3) ∣ Nat.fib (6 * 2 ^ t) ∧ ¬ 2 ^ (t + 4) ∣ Nat.fib (6 * 2 ^ t) ∧
      Nat.fib (6 * 2 ^ t + 1) % 4 = 1 := by
  induction t with
  | zero =>
    have h6 : Nat.fib 6 = 8 := rfl
    have h7 : Nat.fib 7 = 13 := rfl
    show 2 ^ 3 ∣ Nat.fib 6 ∧ ¬ 2 ^ 4 ∣ Nat.fib 6 ∧ Nat.fib 7 % 4 = 1
    rw [h6, h7]
    decide
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hm : 6 * 2 ^ (t + 1) = 2 * (6 * 2 ^ t) := by ring
    rw [hm]
    show 2 ^ (t + 4) ∣ Nat.fib (2 * (6 * 2 ^ t)) ∧ ¬ 2 ^ (t + 5) ∣ Nat.fib (2 * (6 * 2 ^ t)) ∧
      Nat.fib (2 * (6 * 2 ^ t) + 1) % 4 = 1
    exact arx32519_f2_step (6 * 2 ^ t) t h1 h2 h3

lemma arx32519_f2_v2_bound (t : Nat) : ¬ 2 ^ (t + 3) ∣ Nat.fib (3 * 2 ^ t) := by
  cases t with
  | zero =>
    have h3 : Nat.fib 3 = 2 := rfl
    show ¬ 2 ^ 3 ∣ Nat.fib 3
    rw [h3]
    decide
  | succ t =>
    have e : 3 * 2 ^ (t + 1) = 6 * 2 ^ t := by ring
    rw [e]
    exact (arx32519_f2_pow_main t).2.1

theorem arx32519_f2_rank (t j : Nat) (h : 2 ^ (t + 3) ∣ Nat.fib j) : 6 * 2 ^ t ∣ j := by
  have hN : 2 ^ (t + 3) ∣ Nat.fib (6 * 2 ^ t) := (arx32519_f2_pow_main t).1
  have hg : 2 ^ (t + 3) ∣ Nat.fib (Nat.gcd j (6 * 2 ^ t)) := by
    rw [Nat.fib_gcd]; exact Nat.dvd_gcd h hN
  have h2 : 2 ∣ Nat.fib (Nat.gcd j (6 * 2 ^ t)) :=
    dvd_trans (dvd_pow_self 2 (by omega)) hg
  have h3 : 3 ∣ Nat.gcd j (6 * 2 ^ t) := (arx32519_f2_two_dvd_fib_iff _).mp h2
  obtain ⟨h', hh'⟩ := h3
  have hdvdN : Nat.gcd j (6 * 2 ^ t) ∣ 6 * 2 ^ t := Nat.gcd_dvd_right _ _
  have hdvdj : Nat.gcd j (6 * 2 ^ t) ∣ j := Nat.gcd_dvd_left _ _
  rw [hh'] at hdvdN hdvdj hg
  have hh2 : h' ∣ 2 ^ (t + 1) := by
    have e : 6 * 2 ^ t = 3 * 2 ^ (t + 1) := by ring
    rw [e] at hdvdN
    exact (Nat.mul_dvd_mul_iff_left (by norm_num)).mp hdvdN
  obtain ⟨s, hs, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hh2
  rcases Nat.lt_or_ge s (t + 1) with hlt | hge
  · exfalso
    have hsub : 3 * 2 ^ s ∣ 3 * 2 ^ t :=
      Nat.mul_dvd_mul_left 3 (Nat.pow_dvd_pow 2 (by omega))
    have hbad : 2 ^ (t + 3) ∣ Nat.fib (3 * 2 ^ t) :=
      dvd_trans hg (Nat.fib_dvd _ _ hsub)
    exact arx32519_f2_v2_bound t hbad
  · have hs' : s = t + 1 := by omega
    subst hs'
    have e : 3 * 2 ^ (t + 1) = 6 * 2 ^ t := by ring
    rw [e] at hdvdj
    exact hdvdj

theorem arx32519_f2_unique_in_window (t n j : Nat) (hn1 : 6 * 2 ^ t ≤ n)
    (hn2 : n < 12 * 2 ^ t) (hj1 : 1 ≤ j) (hj2 : j ≤ n) (hjne : j ≠ 6 * 2 ^ t) :
    ¬ 2 ^ (t + 3) ∣ Nat.fib j := by
  intro h
  obtain ⟨r, hr⟩ := arx32519_f2_rank t j h
  rcases r with _ | _ | r
  · simp at hr; omega
  · simp at hr; exact hjne hr
  · have e : 6 * 2 ^ t * (r + 1 + 1) = 6 * 2 ^ t * r + 12 * 2 ^ t := by ring
    rw [e] at hr
    omega

end OMA.Arx32519F2
end _Lib_w3_2_fib_two_adic_rank

-- Verified from w4-1-fib_three_adic_block (fib_three_adic_block)
section _Lib_w4_1_fib_three_adic_block
namespace OMA.Arx32519F3

theorem arx32519_f3_fib_four : Nat.fib 4 = 3 := by
  decide

theorem arx32519_f3_three_dvd_fib_iff (j : Nat) : 3 ∣ Nat.fib j ↔ 4 ∣ j := by
  constructor
  · intro h
    have h' : Nat.fib 4 ∣ Nat.fib j := by rw [arx32519_f3_fib_four]; exact h
    have hg : Nat.fib (Nat.gcd 4 j) = Nat.fib 4 := by
      rw [Nat.fib_gcd]; exact Nat.gcd_eq_left h'
    have hd : Nat.gcd 4 j ∣ 4 := Nat.gcd_dvd_left 4 j
    have hle : Nat.gcd 4 j ≤ 4 := Nat.le_of_dvd (by norm_num) hd
    have hj : Nat.gcd 4 j ∣ j := Nat.gcd_dvd_right 4 j
    generalize Nat.gcd 4 j = g at hg hd hle hj
    interval_cases g
    · rw [arx32519_f3_fib_four, Nat.fib_zero] at hg; omega
    · rw [arx32519_f3_fib_four, Nat.fib_one] at hg; omega
    · rw [arx32519_f3_fib_four, Nat.fib_two] at hg; omega
    · omega
    · exact hj
  · intro h
    rw [← arx32519_f3_fib_four]
    exact Nat.fib_dvd 4 j h

theorem arx32519_f3_not_three_dvd_fib_two_mul_pow (t : Nat) : ¬ 3 ∣ Nat.fib (2 * 3 ^ t) := by
  rw [arx32519_f3_three_dvd_fib_iff]
  intro h
  have ho : 3 ^ t % 2 = 1 := by
    rw [Nat.pow_mod]; norm_num
  generalize 3 ^ t = x at h ho
  omega

theorem arx32519_f3_triple (b : Nat) :
    Nat.fib (3 * (b + 1)) = Nat.fib (b + 1) *
      (3 * Nat.fib b ^ 2 + 3 * Nat.fib b * Nat.fib (b + 1) + 2 * Nat.fib (b + 1) ^ 2) := by
  have e1 := Nat.fib_add (b + 1) b
  have e2 := Nat.fib_add (b + 1) (b + 1)
  have e3 := Nat.fib_add (2 * b + 2) b
  have e4 : Nat.fib (b + 1 + 1) = Nat.fib b + Nat.fib (b + 1) := Nat.fib_add_two
  have k1 : b + 1 + b + 1 = 2 * b + 2 := by ring
  have k2 : b + 1 + (b + 1) + 1 = 2 * b + 2 + 1 := by ring
  have k3 : 2 * b + 2 + b + 1 = 3 * (b + 1) := by ring
  rw [k1] at e1
  rw [k2] at e2
  rw [k3] at e3
  rw [e3, e1, e2, e4]
  ring

theorem arx32519_f3_step (b t : Nat) (h1 : 3 ^ (t + 1) ∣ Nat.fib (b + 1))
    (h2 : ¬ 3 ^ (t + 2) ∣ Nat.fib (b + 1)) :
    3 ^ (t + 2) ∣ Nat.fib (3 * (b + 1)) ∧ ¬ 3 ^ (t + 3) ∣ Nat.fib (3 * (b + 1)) := by
  obtain ⟨r, hr⟩ := h1
  have hr3 : ¬ 3 ∣ r := by
    rintro ⟨s, hs⟩
    apply h2
    exact ⟨s, by rw [hr, hs]; ring⟩
  have hx3 : 3 ∣ Nat.fib (b + 1) := by
    rw [hr]; exact Dvd.dvd.mul_right (dvd_pow_self 3 (Nat.succ_ne_zero t)) r
  have hw3 : ¬ 3 ∣ Nat.fib b := by
    intro hw
    have hc := Nat.fib_coprime_fib_succ b
    have h3 : 3 ∣ Nat.gcd (Nat.fib b) (Nat.fib (b + 1)) := Nat.dvd_gcd hw hx3
    rw [hc.gcd_eq_one] at h3
    omega
  obtain ⟨u, hu⟩ := hx3
  have hG3 : ¬ 3 ∣ (Nat.fib b ^ 2 + 3 * Nat.fib b * u + 6 * u ^ 2) := by
    intro hg
    apply hw3
    have h3 : 3 ∣ Nat.fib b ^ 2 := by
      have e' : Nat.fib b ^ 2 + 3 * Nat.fib b * u + 6 * u ^ 2
          = Nat.fib b ^ 2 + 3 * (Nat.fib b * u + 2 * u ^ 2) := by ring
      rw [e'] at hg
      generalize Nat.fib b ^ 2 = A at hg ⊢
      generalize Nat.fib b * u + 2 * u ^ 2 = B at hg
      omega
    exact Nat.prime_three.dvd_of_dvd_pow h3
  have e : 3 * Nat.fib b ^ 2 + 3 * Nat.fib b * Nat.fib (b + 1) + 2 * Nat.fib (b + 1) ^ 2
      = 3 * (Nat.fib b ^ 2 + 3 * Nat.fib b * u + 6 * u ^ 2) := by
    rw [hu]; ring
  have hF : Nat.fib (3 * (b + 1))
      = 3 ^ (t + 2) * (r * (Nat.fib b ^ 2 + 3 * Nat.fib b * u + 6 * u ^ 2)) := by
    rw [arx32519_f3_triple b, e, hr]; ring
  have hrG : ¬ 3 ∣ r * (Nat.fib b ^ 2 + 3 * Nat.fib b * u + 6 * u ^ 2) :=
    fun h => (Nat.prime_three.dvd_mul.mp h).elim hr3 hG3
  refine ⟨⟨_, hF⟩, ?_⟩
  intro h
  rw [hF, show (3 : Nat) ^ (t + 3) = 3 ^ (t + 2) * 3 by ring] at h
  exact hrG ((mul_dvd_mul_iff_left (pow_ne_zero (t + 2) (by norm_num : (3 : Nat) ≠ 0))).mp h)

theorem arx32519_f3_pow_main (t : Nat) :
    3 ^ (t + 1) ∣ Nat.fib (4 * 3 ^ t) ∧ ¬ 3 ^ (t + 2) ∣ Nat.fib (4 * 3 ^ t) := by
  induction t with
  | zero =>
    rw [pow_zero, mul_one, arx32519_f3_fib_four]
    decide
  | succ t ih =>
    obtain ⟨b, hb⟩ : ∃ b, 4 * 3 ^ t = b + 1 :=
      ⟨4 * 3 ^ t - 1, by
        have := pow_pos (by norm_num : (0 : Nat) < 3) t
        omega⟩
    have e : 4 * 3 ^ (t + 1) = 3 * (b + 1) := by rw [← hb]; ring
    rw [hb] at ih
    rw [e]
    exact arx32519_f3_step b t ih.1 ih.2

theorem arx32519_f3_block_identity (a : Nat) :
    Nat.fib (2 * a) = Nat.fib a * (2 * Nat.fib (a + 1) - Nat.fib a) :=
  Nat.fib_two_mul a

theorem arx32519_f3_block_M_mod (a : Nat) (h0 : Nat.fib a % 3 = 0)
    (h2 : Nat.fib (a + 1) % 3 = 2) :
    (2 * Nat.fib (a + 1) - Nat.fib a) % 3 = 1 := by
  have hle : Nat.fib a ≤ Nat.fib (a + 1) := Nat.fib_le_fib_succ
  omega

end OMA.Arx32519F3
end _Lib_w4_1_fib_three_adic_block

-- Verified from w11-1-esc_dag_hn2 (esc_dag_hn2)
section _Lib_w11_1_esc_dag_hn2
namespace OMA.S_arxiv_2611_32519

lemma arx32519_hn2b_L5 (k : Nat) : L 5 k = 2 ^ k * 3 ^ k * 5 ^ k := by
  have h1 : fib 1 = 1 := rfl
  have h2 : fib 2 = 1 := rfl
  have h3 : fib 3 = 2 := rfl
  have h4 : fib 4 = 3 := rfl
  have h5 : fib 5 = 5 := rfl
  have hL : L 5 k = L 0 k * fib 1 ^ k * fib 2 ^ k * fib 3 ^ k * fib 4 ^ k * fib 5 ^ k := rfl
  rw [hL, h1, h2, h3, h4, h5]
  have h0 : L 0 k = 1 := rfl
  rw [h0, one_pow, one_mul, one_mul, one_mul]

lemma arx32519_hn2b_expand (k : Nat) : S 5 k = L 5 k / fib 1 ^ k + (L 5 k / fib 2 ^ k + (L 5 k / fib 3 ^ k + (L 5 k / fib 4 ^ k + (L 5 k / fib 5 ^ k + 0)))) := by
  first
    | rfl
    | (simp [S, List.range_succ, Nat.add_assoc])

lemma arx32519_hn2b_S5 (k : Nat) : S 5 k = 2 ^ k * 3 ^ k * 5 ^ k + 2 ^ k * 3 ^ k * 5 ^ k + 3 ^ k * 5 ^ k + 2 ^ k * 5 ^ k + 2 ^ k * 3 ^ k := by
  have h1 : fib 1 = 1 := rfl
  have h2 : fib 2 = 1 := rfl
  have h3 : fib 3 = 2 := rfl
  have h4 : fib 4 = 3 := rfl
  have h5 : fib 5 = 5 := rfl
  have p2 : 0 < 2 ^ k := by positivity
  have p3 : 0 < 3 ^ k := by positivity
  have p5 : 0 < 5 ^ k := by positivity
  have e3 : 2 ^ k * 3 ^ k * 5 ^ k / 2 ^ k = 3 ^ k * 5 ^ k := by
    rw [Nat.mul_assoc]
    exact Nat.mul_div_cancel_left _ p2
  have e4 : 2 ^ k * 3 ^ k * 5 ^ k / 3 ^ k = 2 ^ k * 5 ^ k := by
    rw [show 2 ^ k * 3 ^ k * 5 ^ k = 3 ^ k * (2 ^ k * 5 ^ k) by ring]
    exact Nat.mul_div_cancel_left _ p3
  have e5 : 2 ^ k * 3 ^ k * 5 ^ k / 5 ^ k = 2 ^ k * 3 ^ k :=
    Nat.mul_div_cancel _ p5
  rw [arx32519_hn2b_expand, h1, h2, h3, h4, h5, one_pow, Nat.div_one, arx32519_hn2b_L5, e3, e4, e5]
  ring

theorem arx32519_hn2 (k : Nat) : ¬ 2 ∣ S 5 k := by
  rw [arx32519_hn2b_S5]
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · subst hk0
    first
      | decide
      | norm_num
  · rw [← even_iff_two_dvd]
    have e2 : Even (2 : Nat) := ⟨1, rfl⟩
    have o3 : ¬ Even (3 : Nat) := by
      first
        | decide
        | (rw [Nat.not_even_iff_odd]; exact ⟨1, rfl⟩)
    have o5 : ¬ Even (5 : Nat) := by
      first
        | decide
        | (rw [Nat.not_even_iff_odd]; exact ⟨2, rfl⟩)
    have hk' : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
    simp [Nat.even_add, Nat.even_mul, Nat.even_pow, hk', e2, o3, o5]

end OMA.S_arxiv_2611_32519
end _Lib_w11_1_esc_dag_hn2

-- Verified from w13-2-general_n_quotient_reduction (general_n_quotient_reduction)
section _Lib_w13_2_general_n_quotient_reduction
namespace OMA.S_arxiv_2611_32519

lemma arx32519_gq_fib_add_two (n : Nat) : fib (n + 2) = fib n + fib (n + 1) := rfl

lemma arx32519_gq_fib_pos : ∀ m : Nat, 1 ≤ fib (m + 1)
  | 0 => by decide
  | 1 => by decide
  | m + 2 => by
    have h := arx32519_gq_fib_pos (m + 1)
    have h' := arx32519_gq_fib_pos m
    have e : fib (m + 2 + 1) = fib (m + 1) + fib (m + 1 + 1) := arx32519_gq_fib_add_two (m + 1)
    omega

lemma arx32519_gq_L_pos (n k : Nat) : 0 < L n k := by
  induction n with
  | zero => show 0 < 1; omega
  | succ n ih =>
    show 0 < L n k * fib (n + 1) ^ k
    have hf : 0 < fib (n + 1) := by have := arx32519_gq_fib_pos n; omega
    exact Nat.mul_pos ih (pow_pos hf k)

lemma arx32519_gq_dvd (n k i : Nat) (hi : i < n) : fib (i + 1) ^ k ∣ L n k := by
  induction n with
  | zero => omega
  | succ n ih =>
    show fib (i + 1) ^ k ∣ L n k * fib (n + 1) ^ k
    by_cases h : i < n
    · exact Dvd.dvd.mul_right (ih h) _
    · have e : i = n := by omega
      subst e
      exact dvd_mul_left _ _

lemma arx32519_gq_prefix (f : Nat → Nat) :
    ∀ m : Nat, f 0 + f 1 + f 2 ≤ ((List.range (m + 3)).map f).sum
  | 0 => by
    show f 0 + f 1 + f 2 ≤ ((List.range 3).map f).sum
    rw [show List.range 3 = [0, 1, 2] from rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  | m + 1 => by
    have ih := arx32519_gq_prefix f m
    rw [show m + 1 + 3 = (m + 3) + 1 from rfl, List.range_succ, List.map_append, List.sum_append]
    omega

lemma arx32519_gq_S_gt (n k : Nat) (hn : 3 ≤ n) : 2 * L n k < S n k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hp : L (m + 3) k / fib (0 + 1) ^ k + L (m + 3) k / fib (1 + 1) ^ k
      + L (m + 3) k / fib (2 + 1) ^ k
      ≤ ((List.range (m + 3)).map (fun i => L (m + 3) k / fib (i + 1) ^ k)).sum :=
    arx32519_gq_prefix (fun i => L (m + 3) k / fib (i + 1) ^ k) m
  have h0 : L (m + 3) k / fib (0 + 1) ^ k = L (m + 3) k := by
    rw [show fib (0 + 1) = 1 from rfl, one_pow, Nat.div_one]
  have h1 : L (m + 3) k / fib (1 + 1) ^ k = L (m + 3) k := by
    rw [show fib (1 + 1) = 1 from rfl, one_pow, Nat.div_one]
  have hd : fib (2 + 1) ^ k ≤ L (m + 3) k :=
    Nat.le_of_dvd (arx32519_gq_L_pos _ _) (arx32519_gq_dvd (m + 3) k 2 (by omega))
  have hq : 0 < fib (2 + 1) ^ k := pow_pos (by decide) k
  have h2 : 0 < L (m + 3) k / fib (2 + 1) ^ k := by
    apply Nat.div_pos <;> assumption
  rw [h0, h1] at hp
  generalize L (m + 3) k / fib (2 + 1) ^ k = c at hp h2
  show 2 * L (m + 3) k < ((List.range (m + 3)).map (fun i => L (m + 3) k / fib (i + 1) ^ k)).sum
  generalize ((List.range (m + 3)).map (fun i => L (m + 3) k / fib (i + 1) ^ k)).sum = T at hp ⊢
  omega

lemma arx32519_gq_q_small (n k : Nat) (hn : 3 ≤ n) (h : S n k ∣ n ^ k * L n k) :
    2 * (n ^ k * L n k / S n k) < n ^ k := by
  have hS := arx32519_gq_S_gt n k hn
  have hq : n ^ k * L n k / S n k * S n k = n ^ k * L n k := Nat.div_mul_cancel h
  generalize n ^ k * L n k / S n k = q at hq ⊢
  have hnk : 0 < n ^ k := pow_pos (by omega) k
  rcases Nat.eq_zero_or_pos q with hq0 | hq0
  · subst hq0; omega
  · have key : 2 * q * L n k < n ^ k * L n k := by
      rw [← hq]
      nlinarith
    exact Nat.lt_of_mul_lt_mul_right key

lemma arx32519_gq_q_val (n k p c : Nat) (hp : p.Prime) (h : S n k ∣ n ^ k * L n k)
    (hS : 0 < S n k) (hv : padicValNat p (S n k) + c ≤ padicValNat p (L n k)) :
    p ^ c ∣ n ^ k * L n k / S n k := by
  have := Fact.mk hp
  have hL := arx32519_gq_L_pos n k
  have hq : n ^ k * L n k / S n k * S n k = n ^ k * L n k := Nat.div_mul_cancel h
  generalize n ^ k * L n k / S n k = q at hq ⊢
  rcases Nat.eq_zero_or_pos q with hq0 | hq0
  · subst hq0; exact dvd_zero _
  have hnk : n ^ k ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hq
    have hpos := Nat.mul_pos hq0 hS
    rw [hq] at hpos
    exact (lt_irrefl 0 hpos).elim
  have e1 := padicValNat.mul (p := p) hq0.ne' hS.ne'
  have e2 := padicValNat.mul (p := p) hnk hL.ne'
  rw [hq] at e1
  have hc : c ≤ padicValNat p q := by omega
  first
  | exact pow_dvd_of_le_padicValNat hc
  | exact (pow_dvd_pow p hc).trans pow_padicValNat_dvd

lemma arx32519_gq_reduction (n k t W : Nat) (hk : 1 ≤ k) (hn : 3 ≤ n) (hW : 1 ≤ W)
    (hsize : 2 * n < 3 * 2 ^ (t + 3))
    (h2 : padicValNat 2 (S n k) + k * (t + 3) ≤ padicValNat 2 (L n k))
    (h3 : padicValNat 3 (S n k) + k * W ≤ padicValNat 3 (L n k)) :
    ¬ (S n k ∣ n ^ k * L n k) := by
  intro h
  have hS : 0 < S n k := by have := arx32519_gq_S_gt n k hn; omega
  have hd2 := arx32519_gq_q_val n k 2 (k * (t + 3)) Nat.prime_two h hS h2
  have hd3 := arx32519_gq_q_val n k 3 (k * W) Nat.prime_three h hS h3
  have hsmall := arx32519_gq_q_small n k hn h
  have hL := arx32519_gq_L_pos n k
  have hq : n ^ k * L n k / S n k * S n k = n ^ k * L n k := Nat.div_mul_cancel h
  generalize n ^ k * L n k / S n k = q at hd2 hd3 hsmall hq
  have hnk : 0 < n ^ k := pow_pos (by omega) k
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · subst h0
      rw [zero_mul] at hq
      have hpos := Nat.mul_pos hnk hL
      rw [← hq] at hpos
      exact (lt_irrefl 0 hpos).elim
    · exact h0
  have hcop : Nat.Coprime (2 ^ (k * (t + 3))) (3 ^ (k * W)) :=
    Nat.Coprime.pow _ _ (by norm_num : Nat.Coprime 2 3)
  have hprod := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hd2 hd3
  have hle := Nat.le_of_dvd hq0 hprod
  have hkW : k ≤ k * W := by nlinarith
  have h3k : 3 ^ k ≤ 3 ^ (k * W) := Nat.pow_le_pow_right (by norm_num) hkW
  have hpow : (2 * n) ^ k < (3 * 2 ^ (t + 3)) ^ k := Nat.pow_lt_pow_left hsize (by omega)
  have hexp : (3 * 2 ^ (t + 3)) ^ k = 3 ^ k * 2 ^ (k * (t + 3)) := by
    rw [Nat.mul_pow, ← pow_mul, mul_comm (t + 3) k]
  have hn2 : n ^ k ≤ (2 * n) ^ k := Nat.pow_le_pow_left (by omega) k
  have hsw : 3 ^ k * 2 ^ (k * (t + 3)) ≤ 2 ^ (k * (t + 3)) * 3 ^ (k * W) := by
    rw [mul_comm (3 ^ k)]
    exact Nat.mul_le_mul_left _ h3k
  have hlt : n ^ k < q := calc
    n ^ k ≤ (2 * n) ^ k := hn2
    _ < (3 * 2 ^ (t + 3)) ^ k := hpow
    _ = 3 ^ k * 2 ^ (k * (t + 3)) := hexp
    _ ≤ 2 ^ (k * (t + 3)) * 3 ^ (k * W) := hsw
    _ ≤ q := hle
  omega

end OMA.S_arxiv_2611_32519
end _Lib_w13_2_general_n_quotient_reduction

-- Verified from w14-1-deficit_two_adic_h2 (deficit_two_adic_h2)
section _Lib_w14_1_deficit_two_adic_h2
namespace OMA.S_arxiv_2611_32519

lemma arx32519_d2_fib_eq : ∀ n, fib n = Nat.fib n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    show fib n + fib (n + 1) = Nat.fib (n + 2)
    rw [Nat.fib_add_two, arx32519_d2_fib_eq n, arx32519_d2_fib_eq (n + 1)]

lemma arx32519_d2_L_succ (n k : Nat) : L (n + 1) k = L n k * fib (n + 1) ^ k := rfl

lemma arx32519_d2_L_pos (n k : Nat) : 0 < L n k := by
  induction n with
  | zero => show 0 < 1; omega
  | succ n ih =>
    rw [arx32519_d2_L_succ]
    have hf : 0 < fib (n + 1) := by
      rw [arx32519_d2_fib_eq]; exact Nat.fib_pos.mpr (by omega)
    exact Nat.mul_pos ih (pow_pos hf k)

lemma arx32519_d2_fib_pow_dvd_L (k : Nat) : ∀ n i, i < n → fib (i + 1) ^ k ∣ L n k := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [arx32519_d2_L_succ]
    by_cases h : i < n
    · exact Dvd.dvd.mul_right (ih i h) _
    · have h' : i = n := by omega
      rw [h']
      exact dvd_mul_left _ _

lemma arx32519_d2_div_mul (n k i : Nat) (hi : i < n) :
    L n k / fib (i + 1) ^ k * fib (i + 1) ^ k = L n k :=
  Nat.div_mul_cancel (arx32519_d2_fib_pow_dvd_L k n i hi)

lemma arx32519_d2_list_sum_range (f : Nat → Nat) :
    ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

lemma arx32519_d2_S_eq_sum (n k : Nat) :
    S n k = ∑ i ∈ Finset.range n, L n k / fib (i + 1) ^ k :=
  arx32519_d2_list_sum_range (fun i => L n k / fib (i + 1) ^ k) n

lemma arx32519_d2_block {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Nat)
    (m : ι) (hms : m ∈ s) (q : Nat) (hm : ¬ q ∣ f m)
    (ho : ∀ j ∈ s, j ≠ m → q ∣ f j) : ¬ q ∣ ∑ j ∈ s, f j := by
  rw [← Finset.add_sum_erase s f hms]
  intro h
  have hrest : q ∣ ∑ j ∈ s.erase m, f j :=
    Finset.dvd_sum (fun j hj => ho j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
  rw [add_comm] at h
  exact hm ((Nat.dvd_add_right hrest).mp h)

lemma arx32519_d2_S_not_dvd (n k m q : Nat) (hm : m < n)
    (hqm : ¬ q ∣ L n k / fib (m + 1) ^ k)
    (hqo : ∀ j, j < n → j ≠ m → q ∣ L n k / fib (j + 1) ^ k) : ¬ q ∣ S n k := by
  rw [arx32519_d2_S_eq_sum]
  exact arx32519_d2_block (Finset.range n) _ m (Finset.mem_range.mpr hm) q hqm
    (fun j hj hne => hqo j (Finset.mem_range.mp hj) hne)

lemma arx32519_d2_dbl (a : Nat) :
    Nat.fib (2 * (a + 1)) = Nat.fib (a + 1) * (Nat.fib (a + 1) + 2 * Nat.fib a) := by
  have h := Nat.fib_add (a + 1) a
  have h2 : Nat.fib (a + 1 + 1) = Nat.fib a + Nat.fib (a + 1) := Nat.fib_add_two
  rw [h2, show a + 1 + a + 1 = 2 * (a + 1) by ring] at h
  rw [h]; ring

lemma arx32519_d2_main_fib (t : Nat) :
    ∃ u, Nat.fib (6 * 2 ^ t) = 2 ^ (t + 3) * u ∧ u % 2 = 1 := by
  induction t with
  | zero => exact ⟨1, by first | rfl | decide | norm_num [Nat.fib_add_two], rfl⟩
  | succ t ih =>
    obtain ⟨u, hu, hu2⟩ := ih
    have hP : 0 < 2 ^ t := pow_pos (by norm_num) t
    obtain ⟨a, ha⟩ : ∃ a, a + 1 = 6 * 2 ^ t := ⟨6 * 2 ^ t - 1, by omega⟩
    have hx : Nat.fib (a + 1) = 2 ^ (t + 3) * u := by rw [ha]; exact hu
    have hy : Nat.fib a % 2 = 1 := by
      have hc : Nat.gcd (Nat.fib a) (Nat.fib (a + 1)) = 1 := Nat.fib_coprime_fib_succ a
      by_contra hne
      have h1 : 2 ∣ Nat.fib a := by omega
      have h2 : 2 ∣ Nat.fib (a + 1) := by
        rw [hx]; exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) u
      have h3 := Nat.dvd_gcd h1 h2
      rw [hc] at h3
      omega
    refine ⟨u * (2 ^ (t + 2) * u + Nat.fib a), ?_, ?_⟩
    · have e : 6 * 2 ^ (t + 1) = 2 * (a + 1) := by rw [ha]; ring
      rw [e, arx32519_d2_dbl, hx]; ring
    · have hw : 2 ∣ 2 ^ (t + 2) * u := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) u
      generalize 2 ^ (t + 2) * u = w at hw
      have hwy : (w + Nat.fib a) % 2 = 1 := by omega
      rw [Nat.mul_mod, hu2, hwy] <;> norm_num

lemma arx32519_d2_half_not (t : Nat) : ¬ 2 ^ (t + 3) ∣ Nat.fib (3 * 2 ^ t) := by
  intro h
  obtain ⟨u, hu, hu2⟩ := arx32519_d2_main_fib t
  have hP : 0 < 2 ^ t := pow_pos (by norm_num) t
  obtain ⟨a, ha⟩ : ∃ a, a + 1 = 3 * 2 ^ t := ⟨3 * 2 ^ t - 1, by omega⟩
  obtain ⟨c, hc⟩ := h
  have hx : Nat.fib (a + 1) = 2 ^ (t + 3) * c := by rw [ha]; exact hc
  have e : 6 * 2 ^ t = 2 * (a + 1) := by rw [ha]; ring
  have key : Nat.fib (6 * 2 ^ t) = 2 ^ (t + 3) * (2 * (c * (2 ^ (t + 2) * c + Nat.fib a))) := by
    rw [e, arx32519_d2_dbl, hx]; ring
  rw [hu] at key
  have hpos : 0 < 2 ^ (t + 3) := pow_pos (by norm_num) _
  have := Nat.eq_of_mul_eq_mul_left hpos key
  omega

lemma arx32519_d2_three_dvd (r : Nat) (h : 2 ∣ Nat.fib r) : 3 ∣ r := by
  have h2 : 2 ∣ Nat.gcd (Nat.fib 3) (Nat.fib r) :=
    Nat.dvd_gcd ⟨1, by first | rfl | decide | norm_num [Nat.fib_add_two]⟩ h
  rw [← Nat.fib_gcd] at h2
  rcases (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_left 3 r) with h1 | h3
  · rw [h1, Nat.fib_one] at h2; omega
  · have := Nat.gcd_dvd_right 3 r
    rw [h3] at this
    exact this

lemma arx32519_d2_other (t j : Nat) (hj1 : 1 ≤ j) (hj2 : j < 12 * 2 ^ t)
    (hjm : j ≠ 6 * 2 ^ t) : ¬ 2 ^ (t + 3) ∣ Nat.fib j := by
  intro h
  obtain ⟨u, hu, _⟩ := arx32519_d2_main_fib t
  have hm : 2 ^ (t + 3) ∣ Nat.fib (6 * 2 ^ t) := ⟨u, hu⟩
  have hg : 2 ^ (t + 3) ∣ Nat.fib (Nat.gcd j (6 * 2 ^ t)) := by
    rw [Nat.fib_gcd]; exact Nat.dvd_gcd h hm
  have hP : 0 < 2 ^ t := pow_pos (by norm_num) t
  have hrj : Nat.gcd j (6 * 2 ^ t) ∣ j := Nat.gcd_dvd_left _ _
  have hrm : Nat.gcd j (6 * 2 ^ t) ∣ 6 * 2 ^ t := Nat.gcd_dvd_right _ _
  generalize Nat.gcd j (6 * 2 ^ t) = r at hg hrj hrm
  have h2 : 2 ∣ Nat.fib r := (dvd_pow_self 2 (by omega)).trans hg
  obtain ⟨s, rfl⟩ := arx32519_d2_three_dvd r h2
  have e6 : 6 * 2 ^ t = 3 * 2 ^ (t + 1) := by ring
  rw [e6] at hrm
  have hs : s ∣ 2 ^ (t + 1) := (mul_dvd_mul_iff_left (by norm_num : (3 : Nat) ≠ 0)).mp hrm
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hs
  rcases Nat.lt_or_ge i (t + 1) with hit | hit
  · have hd : 3 * 2 ^ i ∣ 3 * 2 ^ t := mul_dvd_mul_left 3 (pow_dvd_pow 2 (by omega))
    exact arx32519_d2_half_not t
      (hg.trans (by first | exact Nat.fib_dvd _ _ hd | exact Nat.fib_dvd hd))
  · obtain rfl : i = t + 1 := by omega
    obtain ⟨q, hq⟩ := hrj
    have hq' : j = 6 * 2 ^ t * q := by rw [hq]; ring
    rcases Nat.lt_or_ge q 2 with hq2 | hq2
    · interval_cases q <;> omega
    · have : 6 * 2 ^ t * 2 ≤ 6 * 2 ^ t * q := Nat.mul_le_mul_left _ hq2
      omega

lemma arx32519_d2_v_main (t : Nat) : padicValNat 2 (Nat.fib (6 * 2 ^ t)) = t + 3 := by
  obtain ⟨u, hu, hu2⟩ := arx32519_d2_main_fib t
  have hu0 : u ≠ 0 := by omega
  have hnd : ¬ 2 ∣ u := by omega
  rw [hu, padicValNat.mul (pow_ne_zero _ (by norm_num)) hu0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hnd] <;> simp

lemma arx32519_d2_v_other (t j : Nat) (hj1 : 1 ≤ j) (hj2 : j < 12 * 2 ^ t)
    (hjm : j ≠ 6 * 2 ^ t) : padicValNat 2 (Nat.fib j) ≤ t + 2 := by
  have h0 : Nat.fib j ≠ 0 := (Nat.fib_pos.mpr (by omega)).ne'
  by_contra hc
  exact arx32519_d2_other t j hj1 hj2 hjm ((padicValNat_dvd_iff_le h0).mpr (by omega))

lemma arx32519_d2_dec (n k i : Nat) (hi : i < n) :
    padicValNat 2 (L n k / fib (i + 1) ^ k) + k * padicValNat 2 (fib (i + 1))
      = padicValNat 2 (L n k) ∧ L n k / fib (i + 1) ^ k ≠ 0 := by
  have hm := arx32519_d2_div_mul n k i hi
  have hL : L n k ≠ 0 := (arx32519_d2_L_pos n k).ne'
  have hf : fib (i + 1) ≠ 0 := by
    rw [arx32519_d2_fib_eq]; exact (Nat.fib_pos.mpr (by omega)).ne'
  have hT : L n k / fib (i + 1) ^ k ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hm; exact hL hm.symm
  refine ⟨?_, hT⟩
  have hpw : padicValNat 2 (fib (i + 1) ^ k) = k * padicValNat 2 (fib (i + 1)) := by
    first
      | exact padicValNat.pow k hf
      | exact padicValNat.pow hf
      | exact padicValNat.pow (n := k) hf
      | simp [padicValNat.pow, hf]
  have hv := congrArg (padicValNat 2) hm
  rw [padicValNat.mul hT (pow_ne_zero _ hf), hpw] at hv
  exact hv

lemma arx32519_d2_hv (i : Nat) :
    padicValNat 2 (fib (i + 1)) = padicValNat 2 (Nat.fib (i + 1)) := by
  rw [arx32519_d2_fib_eq]

lemma arx32519_d2_h2 (n k t : Nat) (hk : 1 ≤ k) (hlo : 6 * 2 ^ t ≤ n) (hhi : n < 12 * 2 ^ t) :
    padicValNat 2 (S n k) + k * (t + 3) ≤ padicValNat 2 (L n k) := by
  have hP : 0 < 2 ^ t := pow_pos (by norm_num) t
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 + 1 = 6 * 2 ^ t := ⟨6 * 2 ^ t - 1, by omega⟩
  have hi0n : i0 < n := by omega
  obtain ⟨h0e, h0T⟩ := arx32519_d2_dec n k i0 hi0n
  have hv0 : padicValNat 2 (fib (i0 + 1)) = t + 3 := by
    rw [arx32519_d2_hv, hi0, arx32519_d2_v_main]
  rw [hv0] at h0e
  obtain ⟨e, he⟩ : ∃ e, padicValNat 2 (L n k / fib (i0 + 1) ^ k) = e := ⟨_, rfl⟩
  have hnot0 : ¬ 2 ^ (e + 1) ∣ L n k / fib (i0 + 1) ^ k := by
    rw [padicValNat_dvd_iff_le h0T]; omega
  have hoth : ∀ j, j < n → j ≠ i0 → 2 ^ (e + 1) ∣ L n k / fib (j + 1) ^ k := by
    intro j hj hji
    obtain ⟨hje, hjT⟩ := arx32519_d2_dec n k j hj
    have hb : padicValNat 2 (fib (j + 1)) ≤ t + 2 := by
      rw [arx32519_d2_hv]
      exact arx32519_d2_v_other t (j + 1) (by omega) (by omega) (by omega)
    have hkb : k * padicValNat 2 (fib (j + 1)) ≤ k * (t + 2) := Nat.mul_le_mul_left k hb
    have hk3 : k * (t + 3) = k * (t + 2) + k := by ring
    rw [padicValNat_dvd_iff_le hjT]
    omega
  have hS := arx32519_d2_S_not_dvd n k i0 (2 ^ (e + 1)) hi0n hnot0 hoth
  have hS0 : S n k ≠ 0 := by
    intro h0; rw [h0] at hS; exact hS (dvd_zero _)
  have hSv : padicValNat 2 (S n k) ≤ e := by
    by_contra hc
    exact hS ((padicValNat_dvd_iff_le hS0).mpr (by omega))
  omega

end OMA.S_arxiv_2611_32519
end _Lib_w14_1_deficit_two_adic_h2

-- Verified from w14-2-deficit_three_adic_h3 (deficit_three_adic_h3)
section _Lib_w14_2_deficit_three_adic_h3
namespace OMA.S_arxiv_2611_32519

instance arx32519_d3_fact3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-! ### Fibonacci 3-adic facts (copied from fib_three_adic_block, renamed) -/

theorem arx32519_d3_fib_four : Nat.fib 4 = 3 := by
  decide

theorem arx32519_d3_three_dvd_fib_iff (j : Nat) : 3 ∣ Nat.fib j ↔ 4 ∣ j := by
  constructor
  · intro h
    have h' : Nat.fib 4 ∣ Nat.fib j := by rw [arx32519_d3_fib_four]; exact h
    have hg : Nat.fib (Nat.gcd 4 j) = Nat.fib 4 := by
      rw [Nat.fib_gcd]; exact Nat.gcd_eq_left h'
    have hd : Nat.gcd 4 j ∣ 4 := Nat.gcd_dvd_left 4 j
    have hle : Nat.gcd 4 j ≤ 4 := Nat.le_of_dvd (by norm_num) hd
    have hj : Nat.gcd 4 j ∣ j := Nat.gcd_dvd_right 4 j
    generalize Nat.gcd 4 j = g at hg hd hle hj
    interval_cases g
    · rw [arx32519_d3_fib_four, Nat.fib_zero] at hg; omega
    · rw [arx32519_d3_fib_four, Nat.fib_one] at hg; omega
    · rw [arx32519_d3_fib_four, Nat.fib_two] at hg; omega
    · omega
    · exact hj
  · intro h
    rw [← arx32519_d3_fib_four]
    exact Nat.fib_dvd 4 j h

theorem arx32519_d3_triple (b : Nat) :
    Nat.fib (3 * (b + 1)) = Nat.fib (b + 1) *
      (3 * Nat.fib b ^ 2 + 3 * Nat.fib b * Nat.fib (b + 1) + 2 * Nat.fib (b + 1) ^ 2) := by
  have e1 := Nat.fib_add (b + 1) b
  have e2 := Nat.fib_add (b + 1) (b + 1)
  have e3 := Nat.fib_add (2 * b + 2) b
  have e4 : Nat.fib (b + 1 + 1) = Nat.fib b + Nat.fib (b + 1) := Nat.fib_add_two
  have k1 : b + 1 + b + 1 = 2 * b + 2 := by ring
  have k2 : b + 1 + (b + 1) + 1 = 2 * b + 2 + 1 := by ring
  have k3 : 2 * b + 2 + b + 1 = 3 * (b + 1) := by ring
  rw [k1] at e1
  rw [k2] at e2
  rw [k3] at e3
  rw [e3, e1, e2, e4]
  ring

theorem arx32519_d3_step (b t : Nat) (h1 : 3 ^ (t + 1) ∣ Nat.fib (b + 1))
    (h2 : ¬ 3 ^ (t + 2) ∣ Nat.fib (b + 1)) :
    3 ^ (t + 2) ∣ Nat.fib (3 * (b + 1)) ∧ ¬ 3 ^ (t + 3) ∣ Nat.fib (3 * (b + 1)) := by
  obtain ⟨r, hr⟩ := h1
  have hr3 : ¬ 3 ∣ r := by
    rintro ⟨s, hs⟩
    apply h2
    exact ⟨s, by rw [hr, hs]; ring⟩
  have hx3 : 3 ∣ Nat.fib (b + 1) := by
    rw [hr]; exact Dvd.dvd.mul_right (dvd_pow_self 3 (Nat.succ_ne_zero t)) r
  have hw3 : ¬ 3 ∣ Nat.fib b := by
    intro hw
    have hc := Nat.fib_coprime_fib_succ b
    have h3 : 3 ∣ Nat.gcd (Nat.fib b) (Nat.fib (b + 1)) := Nat.dvd_gcd hw hx3
    rw [hc.gcd_eq_one] at h3
    omega
  obtain ⟨u, hu⟩ := hx3
  have hG3 : ¬ 3 ∣ (Nat.fib b ^ 2 + 3 * Nat.fib b * u + 6 * u ^ 2) := by
    intro hg
    apply hw3
    have h3 : 3 ∣ Nat.fib b ^ 2 := by
      have e' : Nat.fib b ^ 2 + 3 * Nat.fib b * u + 6 * u ^ 2
          = Nat.fib b ^ 2 + 3 * (Nat.fib b * u + 2 * u ^ 2) := by ring
      rw [e'] at hg
      generalize Nat.fib b ^ 2 = A at hg ⊢
      generalize Nat.fib b * u + 2 * u ^ 2 = B at hg
      omega
    exact Nat.prime_three.dvd_of_dvd_pow h3
  have e : 3 * Nat.fib b ^ 2 + 3 * Nat.fib b * Nat.fib (b + 1) + 2 * Nat.fib (b + 1) ^ 2
      = 3 * (Nat.fib b ^ 2 + 3 * Nat.fib b * u + 6 * u ^ 2) := by
    rw [hu]; ring
  have hF : Nat.fib (3 * (b + 1))
      = 3 ^ (t + 2) * (r * (Nat.fib b ^ 2 + 3 * Nat.fib b * u + 6 * u ^ 2)) := by
    rw [arx32519_d3_triple b, e, hr]; ring
  have hrG : ¬ 3 ∣ r * (Nat.fib b ^ 2 + 3 * Nat.fib b * u + 6 * u ^ 2) :=
    fun h => (Nat.prime_three.dvd_mul.mp h).elim hr3 hG3
  refine ⟨⟨_, hF⟩, ?_⟩
  intro h
  rw [hF, show (3 : Nat) ^ (t + 3) = 3 ^ (t + 2) * 3 by ring] at h
  exact hrG ((mul_dvd_mul_iff_left (pow_ne_zero (t + 2) (by norm_num : (3 : Nat) ≠ 0))).mp h)

theorem arx32519_d3_pow_main (t : Nat) :
    3 ^ (t + 1) ∣ Nat.fib (4 * 3 ^ t) ∧ ¬ 3 ^ (t + 2) ∣ Nat.fib (4 * 3 ^ t) := by
  induction t with
  | zero =>
    rw [pow_zero, mul_one, arx32519_d3_fib_four]
    decide
  | succ t ih =>
    obtain ⟨b, hb⟩ : ∃ b, 4 * 3 ^ t = b + 1 :=
      ⟨4 * 3 ^ t - 1, by
        have := pow_pos (by norm_num : (0 : Nat) < 3) t
        omega⟩
    have e : 4 * 3 ^ (t + 1) = 3 * (b + 1) := by rw [← hb]; ring
    rw [hb] at ih
    rw [e]
    exact arx32519_d3_step b t ih.1 ih.2

theorem arx32519_d3_block_identity (a : Nat) :
    Nat.fib (2 * a) = Nat.fib a * (2 * Nat.fib (a + 1) - Nat.fib a) :=
  Nat.fib_two_mul a

theorem arx32519_d3_block_M_mod (a : Nat) (h0 : Nat.fib a % 3 = 0)
    (h2 : Nat.fib (a + 1) % 3 = 2) :
    (2 * Nat.fib (a + 1) - Nat.fib a) % 3 = 1 := by
  have hle : Nat.fib a ≤ Nat.fib (a + 1) := Nat.fib_le_fib_succ
  omega

lemma arx32519_d3_v_fib_a (s : Nat) : padicValNat 3 (Nat.fib (4 * 3 ^ s)) = s + 1 := by
  have hpos : Nat.fib (4 * 3 ^ s) ≠ 0 := by
    apply Nat.pos_iff_ne_zero.mp
    apply Nat.fib_pos.mpr
    have := pow_pos (by norm_num : (0 : Nat) < 3) s
    omega
  obtain ⟨h1, h2⟩ := arx32519_d3_pow_main s
  rw [padicValNat_dvd_iff_le hpos] at h1 h2
  omega

lemma arx32519_d3_rank (s j : Nat) (h : 3 ^ (s + 1) ∣ Nat.fib j) : 4 * 3 ^ s ∣ j := by
  have h3 : 3 ∣ Nat.fib j := (dvd_pow_self 3 (Nat.succ_ne_zero s)).trans h
  have h4j : 4 ∣ j := (arx32519_d3_three_dvd_fib_iff j).mp h3
  have hg : Nat.fib (Nat.gcd (4 * 3 ^ s) j) = Nat.gcd (Nat.fib (4 * 3 ^ s)) (Nat.fib j) :=
    Nat.fib_gcd _ _
  have hgd : 3 ^ (s + 1) ∣ Nat.fib (Nat.gcd (4 * 3 ^ s) j) := by
    rw [hg]; exact Nat.dvd_gcd (arx32519_d3_pow_main s).1 h
  have h4g : 4 ∣ Nat.gcd (4 * 3 ^ s) j := Nat.dvd_gcd (dvd_mul_right 4 _) h4j
  obtain ⟨g', hg'⟩ := h4g
  have hga : Nat.gcd (4 * 3 ^ s) j ∣ 4 * 3 ^ s := Nat.gcd_dvd_left _ _
  have hgj : Nat.gcd (4 * 3 ^ s) j ∣ j := Nat.gcd_dvd_right _ _
  rw [hg'] at hga hgj hgd
  have hg'd : g' ∣ 3 ^ s := (mul_dvd_mul_iff_left (by norm_num : (4 : Nat) ≠ 0)).mp hga
  obtain ⟨v, hv, hvg⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hg'd
  rw [hvg] at hgj hgd
  rcases Nat.lt_or_ge v s with hlt | hge
  · exfalso
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have hdv : 4 * 3 ^ v ∣ 4 * 3 ^ t :=
      Nat.mul_dvd_mul_left 4 (Nat.pow_dvd_pow 3 (by omega))
    have hf : Nat.fib (4 * 3 ^ v) ∣ Nat.fib (4 * 3 ^ t) := Nat.fib_dvd _ _ hdv
    exact (arx32519_d3_pow_main t).2 (hgd.trans hf)
  · have hvs : v = s := by omega
    rw [hvs] at hgj
    exact hgj

lemma arx32519_d3_other (s n j : Nat) (hhi : n < 12 * 3 ^ s) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (ha : j ≠ 4 * 3 ^ s) (h2a : j ≠ 2 * (4 * 3 ^ s)) : ¬ 3 ^ (s + 1) ∣ Nat.fib j := by
  intro h
  obtain ⟨c, hc⟩ := arx32519_d3_rank s j h
  have hc3 : c < 3 := by
    by_contra hc3
    have hm : 4 * 3 ^ s * 3 ≤ 4 * 3 ^ s * c := Nat.mul_le_mul (le_refl _) (by omega)
    rw [← hc] at hm
    omega
  interval_cases c <;> omega

lemma arx32519_d3_fib_period (m : Nat) : Nat.fib (m + 8) % 3 = Nat.fib m % 3 := by
  have e7 : Nat.fib 7 = 13 := by decide
  have e8 : Nat.fib (7 + 1) = 21 := by decide
  have h : Nat.fib (m + 8) = Nat.fib m * 13 + Nat.fib (m + 1) * 21 := by
    rw [show m + 8 = m + 7 + 1 by ring, Nat.fib_add, e7, e8]
  omega

lemma arx32519_d3_fib_mod_five (q : Nat) : Nat.fib (8 * q + 5) % 3 = 2 := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [show 8 * (q + 1) + 5 = (8 * q + 5) + 8 by ring, arx32519_d3_fib_period]
    exact ih

lemma arx32519_d3_fib_a_succ_mod (s : Nat) : Nat.fib (4 * 3 ^ s + 1) % 3 = 2 := by
  have ho : 3 ^ s % 2 = 1 := by
    rw [Nat.pow_mod]; norm_num
  obtain ⟨q, hq⟩ : ∃ q, 4 * 3 ^ s + 1 = 8 * q + 5 := ⟨3 ^ s / 2, by omega⟩
  rw [hq]
  exact arx32519_d3_fib_mod_five q

/-! ### Encoding bridge (copied from valuation_isolation_bridge, renamed) -/

lemma arx32519_d3_L_succ (n k : Nat) : L (n + 1) k = L n k * fib (n + 1) ^ k := rfl

lemma arx32519_d3_fib_eq : ∀ n, fib n = Nat.fib n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    show fib n + fib (n + 1) = Nat.fib (n + 2)
    rw [Nat.fib_add_two, arx32519_d3_fib_eq n, arx32519_d3_fib_eq (n + 1)]

lemma arx32519_d3_fib_ne (i : Nat) : fib (i + 1) ≠ 0 := by
  rw [arx32519_d3_fib_eq]
  exact (Nat.fib_pos.mpr (Nat.succ_pos i)).ne'

lemma arx32519_d3_L_pos (n k : Nat) : 0 < L n k := by
  induction n with
  | zero => show 0 < 1; omega
  | succ n ih =>
    rw [arx32519_d3_L_succ]
    exact Nat.mul_pos ih (pow_pos (Nat.pos_of_ne_zero (arx32519_d3_fib_ne n)) k)

lemma arx32519_d3_fib_pow_dvd_L (k : Nat) : ∀ n i, i < n → fib (i + 1) ^ k ∣ L n k := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [arx32519_d3_L_succ]
    by_cases h : i < n
    · exact Dvd.dvd.mul_right (ih i h) _
    · have h' : i = n := by omega
      rw [h']
      exact dvd_mul_left _ _

lemma arx32519_d3_div_mul (n k i : Nat) (hi : i < n) :
    L n k / fib (i + 1) ^ k * fib (i + 1) ^ k = L n k :=
  Nat.div_mul_cancel (arx32519_d3_fib_pow_dvd_L k n i hi)

lemma arx32519_d3_list_sum_range (f : Nat → Nat) :
    ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

lemma arx32519_d3_S_eq_sum (n k : Nat) :
    S n k = ∑ i ∈ Finset.range n, L n k / fib (i + 1) ^ k :=
  arx32519_d3_list_sum_range (fun i => L n k / fib (i + 1) ^ k) n

lemma arx32519_d3_T_ne (n k i : Nat) (hi : i < n) : L n k / fib (i + 1) ^ k ≠ 0 := by
  intro h
  have := arx32519_d3_div_mul n k i hi
  rw [h, zero_mul] at this
  exact (arx32519_d3_L_pos n k).ne' this.symm

/-! ### Generic dominant-block lemma -/

lemma arx32519_d3_block {ι : Type*} [DecidableEq ι] (s B : Finset ι) (hB : B ⊆ s)
    (f : ι → Nat) (q : Nat) (hblk : ¬ q ∣ ∑ j ∈ B, f j)
    (ho : ∀ j ∈ s, j ∉ B → q ∣ f j) : ¬ q ∣ ∑ j ∈ s, f j := by
  rw [← Finset.sum_sdiff hB]
  intro h
  have hrest : q ∣ ∑ j ∈ s \ B, f j :=
    Finset.dvd_sum (fun j hj => ho j (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hj).2)
  exact hblk ((Nat.dvd_add_right hrest).mp h)

lemma arx32519_d3_S_block (n k q : Nat) (B : Finset Nat) (hB : ∀ i ∈ B, i < n)
    (hblk : ¬ q ∣ ∑ i ∈ B, L n k / fib (i + 1) ^ k)
    (ho : ∀ i, i < n → i ∉ B → q ∣ L n k / fib (i + 1) ^ k) : ¬ q ∣ S n k := by
  rw [arx32519_d3_S_eq_sum]
  exact arx32519_d3_block (Finset.range n) B (fun i hi => Finset.mem_range.mpr (hB i hi)) _ q
    hblk (fun i hi hni => ho i (Finset.mem_range.mp hi) hni)

/-! ### Valuation bookkeeping -/

lemma arx32519_d3_vL (n k i : Nat) (hi : i < n) :
    padicValNat 3 (L n k) =
      padicValNat 3 (L n k / fib (i + 1) ^ k) + k * padicValNat 3 (fib (i + 1)) := by
  conv_lhs => rw [← arx32519_d3_div_mul n k i hi]
  rw [padicValNat.mul (arx32519_d3_T_ne n k i hi) (pow_ne_zero k (arx32519_d3_fib_ne i)),
    padicValNat.pow]

lemma arx32519_d3_other_dvd (n k s e i : Nat) (hk : 1 ≤ k) (hhi : n < 12 * 3 ^ s)
    (hi : i < n) (ha : i + 1 ≠ 4 * 3 ^ s) (h2a : i + 1 ≠ 2 * (4 * 3 ^ s))
    (hL : padicValNat 3 (L n k) = e + k * (s + 1)) :
    3 ^ (e + 1) ∣ L n k / fib (i + 1) ^ k := by
  have hnd : ¬ 3 ^ (s + 1) ∣ fib (i + 1) := by
    rw [arx32519_d3_fib_eq]
    exact arx32519_d3_other s n (i + 1) hhi (by omega) (by omega) ha h2a
  have hv : padicValNat 3 (fib (i + 1)) ≤ s := by
    rw [padicValNat_dvd_iff_le (arx32519_d3_fib_ne i)] at hnd
    omega
  have hLi := arx32519_d3_vL n k i hi
  rw [padicValNat_dvd_iff_le (arx32519_d3_T_ne n k i hi)]
  have hkv : k * padicValNat 3 (fib (i + 1)) ≤ k * s := Nat.mul_le_mul (le_refl k) hv
  have hks : k * (s + 1) = k * s + k := by ring
  omega

/-! ### Main deficit lemma -/

theorem arx32519_d3_h3 (n k s : Nat) (hk : 1 ≤ k) (hlo : 4 * 3 ^ s ≤ n)
    (hhi : n < 12 * 3 ^ s) :
    padicValNat 3 (S n k) + k * (s + 1) ≤ padicValNat 3 (L n k) := by
  have hP : 0 < 3 ^ s := pow_pos (by norm_num) s
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = 4 * 3 ^ s := ⟨4 * 3 ^ s - 1, by omega⟩
  have hmn : m < n := by omega
  have hfa : padicValNat 3 (fib (m + 1)) = s + 1 := by
    rw [arx32519_d3_fib_eq, hm]
    exact arx32519_d3_v_fib_a s
  have hLm := arx32519_d3_vL n k m hmn
  rw [hfa] at hLm
  have hSne : S n k ≠ 0 := by
    rw [arx32519_d3_S_eq_sum]
    intro h0
    exact arx32519_d3_T_ne n k m hmn
      ((Finset.sum_eq_zero_iff.mp h0) m (Finset.mem_range.mpr hmn))
  suffices hns : ¬ 3 ^ (padicValNat 3 (L n k / fib (m + 1) ^ k) + 1) ∣ S n k by
    rw [padicValNat_dvd_iff_le hSne] at hns
    omega
  rcases Nat.lt_or_ge n (2 * (4 * 3 ^ s)) with h1 | h2
  · refine arx32519_d3_S_block n k _ {m} ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_singleton] at hi
      omega
    · rw [Finset.sum_singleton]
      exact pow_succ_padicValNat_not_dvd (arx32519_d3_T_ne n k m hmn)
    · intro i hi hni
      have hne : i ≠ m := fun h => hni (Finset.mem_singleton.mpr h)
      exact arx32519_d3_other_dvd n k s _ i hk hhi hi (by omega) (by omega) hLm
  · obtain ⟨m2, hm2⟩ : ∃ m2, m2 + 1 = 2 * (4 * 3 ^ s) := ⟨2 * (4 * 3 ^ s) - 1, by omega⟩
    have hm2n : m2 < n := by omega
    have hmm2 : m ≠ m2 := by omega
    have hM3 : (2 * Nat.fib (4 * 3 ^ s + 1) - Nat.fib (4 * 3 ^ s)) % 3 = 1 := by
      apply arx32519_d3_block_M_mod
      · obtain ⟨c, hc⟩ := (dvd_pow_self 3 (Nat.succ_ne_zero s)).trans (arx32519_d3_pow_main s).1
        omega
      · exact arx32519_d3_fib_a_succ_mod s
    generalize hMdef : 2 * Nat.fib (4 * 3 ^ s + 1) - Nat.fib (4 * 3 ^ s) = M at hM3
    have hfib2 : fib (m2 + 1) = fib (m + 1) * M := by
      rw [arx32519_d3_fib_eq, arx32519_d3_fib_eq, hm2, hm, arx32519_d3_block_identity, hMdef]
    have hrel : L n k / fib (m + 1) ^ k = L n k / fib (m2 + 1) ^ k * M ^ k := by
      have e1 := arx32519_d3_div_mul n k m hmn
      have e2 := arx32519_d3_div_mul n k m2 hm2n
      generalize L n k / fib (m2 + 1) ^ k = T2 at e2 ⊢
      generalize L n k / fib (m + 1) ^ k = T1 at e1 ⊢
      rw [hfib2, mul_pow] at e2
      apply Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_ne_zero (arx32519_d3_fib_ne m)) k)
      rw [e1, ← e2]
      ring
    have hMk : ¬ 3 ∣ M ^ k := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.pow_mod, hM3]
      norm_num
    have hMk1 : ¬ 3 ∣ M ^ k + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hM3]
      norm_num
    refine arx32519_d3_S_block n k _ {m, m2} ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_insert, Finset.mem_singleton] at hi
      omega
    · rw [Finset.sum_pair hmm2, hrel]
      have hT2 := arx32519_d3_T_ne n k m2 hm2n
      have hMne : M ^ k ≠ 0 := by
        intro h
        apply hMk
        rw [h]
        exact dvd_zero 3
      have hne1 : M ^ k + 1 ≠ 0 := by omega
      have hv1 : padicValNat 3 (L n k / fib (m2 + 1) ^ k * M ^ k)
          = padicValNat 3 (L n k / fib (m2 + 1) ^ k) := by
        rw [padicValNat.mul hT2 hMne, padicValNat.eq_zero_of_not_dvd hMk, add_zero]
      rw [hv1]
      have hfac : L n k / fib (m2 + 1) ^ k * M ^ k + L n k / fib (m2 + 1) ^ k
          = L n k / fib (m2 + 1) ^ k * (M ^ k + 1) := by ring
      rw [hfac]
      have hv2 : padicValNat 3 (L n k / fib (m2 + 1) ^ k * (M ^ k + 1))
          = padicValNat 3 (L n k / fib (m2 + 1) ^ k) := by
        rw [padicValNat.mul hT2 hne1, padicValNat.eq_zero_of_not_dvd hMk1, add_zero]
      have hnd := pow_succ_padicValNat_not_dvd (p := 3) (mul_ne_zero hT2 hne1)
      rwa [hv2] at hnd
    · intro i hi hni
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
      exact arx32519_d3_other_dvd n k s _ i hk hhi hi (by omega) (by omega) hLm

end OMA.S_arxiv_2611_32519
end _Lib_w14_2_deficit_three_adic_h3

-- Verified from w15-3-final_assembly_solution (final_assembly_solution)
section _Lib_w15_3_final_assembly_solution
namespace OMA.S_arxiv_2611_32519

lemma arx32519_fa_fib_one : fib 1 = 1 := rfl

lemma arx32519_fa_fib_two : fib 2 = 1 := rfl

lemma arx32519_fa_L_one (k : Nat) : L 1 k = 1 := by
  show L 0 k * fib 1 ^ k = 1
  simp [L, arx32519_fa_fib_one]

lemma arx32519_fa_L_two (k : Nat) : L 2 k = 1 := by
  show L 1 k * fib 2 ^ k = 1
  rw [arx32519_fa_L_one, arx32519_fa_fib_two]
  simp

lemma arx32519_fa_S_one (k : Nat) : S 1 k = 1 := by
  simp [S, arx32519_fa_L_one, arx32519_fa_fib_one]

lemma arx32519_fa_S_two (k : Nat) : S 2 k = 2 := by
  simp [S, List.range_succ, arx32519_fa_L_two, arx32519_fa_fib_one, arx32519_fa_fib_two]

theorem arx32519_fa_if_direction (k : Nat) (hk : 1 ≤ k) (n : Nat) (h : n = 1 ∨ n = 2) :
    S n k ∣ n ^ k * L n k := by
  rcases h with rfl | rfl
  · rw [arx32519_fa_S_one]
    exact one_dvd _
  · rw [arx32519_fa_S_two, arx32519_fa_L_two, mul_one]
    exact dvd_pow_self 2 (by omega)

end OMA.S_arxiv_2611_32519
end _Lib_w15_3_final_assembly_solution

-- Verified from w15-1-big_n_close (big_n_close)
section _Lib_w15_1_big_n_close
namespace OMA.S_arxiv_2611_32519

lemma arx32519_gq_fib_add_two_w15_1 (n : Nat) : fib (n + 2) = fib n + fib (n + 1) := rfl

lemma arx32519_gq_fib_pos_w15_1 : ∀ m : Nat, 1 ≤ fib (m + 1)
  | 0 => by decide
  | 1 => by decide
  | m + 2 => by
    have h := arx32519_gq_fib_pos_w15_1 (m + 1)
    have h' := arx32519_gq_fib_pos_w15_1 m
    have e : fib (m + 2 + 1) = fib (m + 1) + fib (m + 1 + 1) := arx32519_gq_fib_add_two_w15_1 (m + 1)
    omega

lemma arx32519_gq_L_pos_w15_1 (n k : Nat) : 0 < L n k := by
  induction n with
  | zero => show 0 < 1; omega
  | succ n ih =>
    show 0 < L n k * fib (n + 1) ^ k
    have hf : 0 < fib (n + 1) := by have := arx32519_gq_fib_pos_w15_1 n; omega
    exact Nat.mul_pos ih (pow_pos hf k)

lemma arx32519_gq_dvd_w15_1 (n k i : Nat) (hi : i < n) : fib (i + 1) ^ k ∣ L n k := by
  induction n with
  | zero => omega
  | succ n ih =>
    show fib (i + 1) ^ k ∣ L n k * fib (n + 1) ^ k
    by_cases h : i < n
    · exact Dvd.dvd.mul_right (ih h) _
    · have e : i = n := by omega
      subst e
      exact dvd_mul_left _ _

lemma arx32519_gq_prefix_w15_1 (f : Nat → Nat) :
    ∀ m : Nat, f 0 + f 1 + f 2 ≤ ((List.range (m + 3)).map f).sum
  | 0 => by
    show f 0 + f 1 + f 2 ≤ ((List.range 3).map f).sum
    rw [show List.range 3 = [0, 1, 2] from rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  | m + 1 => by
    have ih := arx32519_gq_prefix_w15_1 f m
    rw [show m + 1 + 3 = (m + 3) + 1 from rfl, List.range_succ, List.map_append, List.sum_append]
    omega

lemma arx32519_gq_S_gt_w15_1 (n k : Nat) (hn : 3 ≤ n) : 2 * L n k < S n k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hp : L (m + 3) k / fib (0 + 1) ^ k + L (m + 3) k / fib (1 + 1) ^ k
      + L (m + 3) k / fib (2 + 1) ^ k
      ≤ ((List.range (m + 3)).map (fun i => L (m + 3) k / fib (i + 1) ^ k)).sum :=
    arx32519_gq_prefix_w15_1 (fun i => L (m + 3) k / fib (i + 1) ^ k) m
  have h0 : L (m + 3) k / fib (0 + 1) ^ k = L (m + 3) k := by
    rw [show fib (0 + 1) = 1 from rfl, one_pow, Nat.div_one]
  have h1 : L (m + 3) k / fib (1 + 1) ^ k = L (m + 3) k := by
    rw [show fib (1 + 1) = 1 from rfl, one_pow, Nat.div_one]
  have hd : fib (2 + 1) ^ k ≤ L (m + 3) k :=
    Nat.le_of_dvd (arx32519_gq_L_pos_w15_1 _ _) (arx32519_gq_dvd_w15_1 (m + 3) k 2 (by omega))
  have hq : 0 < fib (2 + 1) ^ k := pow_pos (by decide) k
  have h2 : 0 < L (m + 3) k / fib (2 + 1) ^ k := by
    apply Nat.div_pos <;> assumption
  rw [h0, h1] at hp
  generalize L (m + 3) k / fib (2 + 1) ^ k = c at hp h2
  show 2 * L (m + 3) k < ((List.range (m + 3)).map (fun i => L (m + 3) k / fib (i + 1) ^ k)).sum
  generalize ((List.range (m + 3)).map (fun i => L (m + 3) k / fib (i + 1) ^ k)).sum = T at hp ⊢
  omega

lemma arx32519_gq_q_small_w15_1 (n k : Nat) (hn : 3 ≤ n) (h : S n k ∣ n ^ k * L n k) :
    2 * (n ^ k * L n k / S n k) < n ^ k := by
  have hS := arx32519_gq_S_gt_w15_1 n k hn
  have hq : n ^ k * L n k / S n k * S n k = n ^ k * L n k := Nat.div_mul_cancel h
  generalize n ^ k * L n k / S n k = q at hq ⊢
  have hnk : 0 < n ^ k := pow_pos (by omega) k
  rcases Nat.eq_zero_or_pos q with hq0 | hq0
  · subst hq0; omega
  · have key : 2 * q * L n k < n ^ k * L n k := by
      rw [← hq]
      nlinarith
    exact Nat.lt_of_mul_lt_mul_right key

lemma arx32519_gq_q_val_w15_1 (n k p c : Nat) (hp : p.Prime) (h : S n k ∣ n ^ k * L n k)
    (hS : 0 < S n k) (hv : padicValNat p (S n k) + c ≤ padicValNat p (L n k)) :
    p ^ c ∣ n ^ k * L n k / S n k := by
  have := Fact.mk hp
  have hL := arx32519_gq_L_pos_w15_1 n k
  have hq : n ^ k * L n k / S n k * S n k = n ^ k * L n k := Nat.div_mul_cancel h
  generalize n ^ k * L n k / S n k = q at hq ⊢
  rcases Nat.eq_zero_or_pos q with hq0 | hq0
  · subst hq0; exact dvd_zero _
  have hnk : n ^ k ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hq
    have hpos := Nat.mul_pos hq0 hS
    rw [hq] at hpos
    exact (lt_irrefl 0 hpos).elim
  have e1 := padicValNat.mul (p := p) hq0.ne' hS.ne'
  have e2 := padicValNat.mul (p := p) hnk hL.ne'
  rw [hq] at e1
  have hc : c ≤ padicValNat p q := by omega
  first
  | exact pow_dvd_of_le_padicValNat hc
  | exact (pow_dvd_pow p hc).trans pow_padicValNat_dvd

lemma arx32519_gq_reduction_w15_1 (n k t W : Nat) (hk : 1 ≤ k) (hn : 3 ≤ n) (hW : 1 ≤ W)
    (hsize : 2 * n < 3 * 2 ^ (t + 3))
    (h2 : padicValNat 2 (S n k) + k * (t + 3) ≤ padicValNat 2 (L n k))
    (h3 : padicValNat 3 (S n k) + k * W ≤ padicValNat 3 (L n k)) :
    ¬ (S n k ∣ n ^ k * L n k) := by
  intro h
  have hS : 0 < S n k := by have := arx32519_gq_S_gt_w15_1 n k hn; omega
  have hd2 := arx32519_gq_q_val_w15_1 n k 2 (k * (t + 3)) Nat.prime_two h hS h2
  have hd3 := arx32519_gq_q_val_w15_1 n k 3 (k * W) Nat.prime_three h hS h3
  have hsmall := arx32519_gq_q_small_w15_1 n k hn h
  have hL := arx32519_gq_L_pos_w15_1 n k
  have hq : n ^ k * L n k / S n k * S n k = n ^ k * L n k := Nat.div_mul_cancel h
  generalize n ^ k * L n k / S n k = q at hd2 hd3 hsmall hq
  have hnk : 0 < n ^ k := pow_pos (by omega) k
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · subst h0
      rw [zero_mul] at hq
      have hpos := Nat.mul_pos hnk hL
      rw [← hq] at hpos
      exact (lt_irrefl 0 hpos).elim
    · exact h0
  have hcop : Nat.Coprime (2 ^ (k * (t + 3))) (3 ^ (k * W)) :=
    Nat.Coprime.pow _ _ (by norm_num : Nat.Coprime 2 3)
  have hprod := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hd2 hd3
  have hle := Nat.le_of_dvd hq0 hprod
  have hkW : k ≤ k * W := by nlinarith
  have h3k : 3 ^ k ≤ 3 ^ (k * W) := Nat.pow_le_pow_right (by norm_num) hkW
  have hpow : (2 * n) ^ k < (3 * 2 ^ (t + 3)) ^ k := Nat.pow_lt_pow_left hsize (by omega)
  have hexp : (3 * 2 ^ (t + 3)) ^ k = 3 ^ k * 2 ^ (k * (t + 3)) := by
    rw [Nat.mul_pow, ← pow_mul, mul_comm (t + 3) k]
  have hn2 : n ^ k ≤ (2 * n) ^ k := Nat.pow_le_pow_left (by omega) k
  have hsw : 3 ^ k * 2 ^ (k * (t + 3)) ≤ 2 ^ (k * (t + 3)) * 3 ^ (k * W) := by
    rw [mul_comm (3 ^ k)]
    exact Nat.mul_le_mul_left _ h3k
  have hlt : n ^ k < q := calc
    n ^ k ≤ (2 * n) ^ k := hn2
    _ < (3 * 2 ^ (t + 3)) ^ k := hpow
    _ = 3 ^ k * 2 ^ (k * (t + 3)) := hexp
    _ ≤ 2 ^ (k * (t + 3)) * 3 ^ (k * W) := hsw
    _ ≤ q := hle
  omega

lemma arx32519_d2_fib_eq_w15_1 : ∀ n, fib n = Nat.fib n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    show fib n + fib (n + 1) = Nat.fib (n + 2)
    rw [Nat.fib_add_two, arx32519_d2_fib_eq_w15_1 n, arx32519_d2_fib_eq_w15_1 (n + 1)]

lemma arx32519_d2_L_succ_w15_1 (n k : Nat) : L (n + 1) k = L n k * fib (n + 1) ^ k := rfl

lemma arx32519_d2_L_pos_w15_1 (n k : Nat) : 0 < L n k := by
  induction n with
  | zero => show 0 < 1; omega
  | succ n ih =>
    rw [arx32519_d2_L_succ_w15_1]
    have hf : 0 < fib (n + 1) := by
      rw [arx32519_d2_fib_eq_w15_1]; exact Nat.fib_pos.mpr (by omega)
    exact Nat.mul_pos ih (pow_pos hf k)

lemma arx32519_d2_fib_pow_dvd_L_w15_1 (k : Nat) : ∀ n i, i < n → fib (i + 1) ^ k ∣ L n k := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [arx32519_d2_L_succ_w15_1]
    by_cases h : i < n
    · exact Dvd.dvd.mul_right (ih i h) _
    · have h' : i = n := by omega
      rw [h']
      exact dvd_mul_left _ _

lemma arx32519_d2_div_mul_w15_1 (n k i : Nat) (hi : i < n) :
    L n k / fib (i + 1) ^ k * fib (i + 1) ^ k = L n k :=
  Nat.div_mul_cancel (arx32519_d2_fib_pow_dvd_L_w15_1 k n i hi)

lemma arx32519_d2_list_sum_range_w15_1 (f : Nat → Nat) :
    ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

lemma arx32519_d2_S_eq_sum_w15_1 (n k : Nat) :
    S n k = ∑ i ∈ Finset.range n, L n k / fib (i + 1) ^ k :=
  arx32519_d2_list_sum_range_w15_1 (fun i => L n k / fib (i + 1) ^ k) n

lemma arx32519_d2_block_w15_1 {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Nat)
    (m : ι) (hms : m ∈ s) (q : Nat) (hm : ¬ q ∣ f m)
    (ho : ∀ j ∈ s, j ≠ m → q ∣ f j) : ¬ q ∣ ∑ j ∈ s, f j := by
  rw [← Finset.add_sum_erase s f hms]
  intro h
  have hrest : q ∣ ∑ j ∈ s.erase m, f j :=
    Finset.dvd_sum (fun j hj => ho j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
  rw [add_comm] at h
  exact hm ((Nat.dvd_add_right hrest).mp h)

lemma arx32519_d2_S_not_dvd_w15_1 (n k m q : Nat) (hm : m < n)
    (hqm : ¬ q ∣ L n k / fib (m + 1) ^ k)
    (hqo : ∀ j, j < n → j ≠ m → q ∣ L n k / fib (j + 1) ^ k) : ¬ q ∣ S n k := by
  rw [arx32519_d2_S_eq_sum_w15_1]
  exact arx32519_d2_block_w15_1 (Finset.range n) _ m (Finset.mem_range.mpr hm) q hqm
    (fun j hj hne => hqo j (Finset.mem_range.mp hj) hne)

lemma arx32519_d2_dbl_w15_1 (a : Nat) :
    Nat.fib (2 * (a + 1)) = Nat.fib (a + 1) * (Nat.fib (a + 1) + 2 * Nat.fib a) := by
  have h := Nat.fib_add (a + 1) a
  have h2 : Nat.fib (a + 1 + 1) = Nat.fib a + Nat.fib (a + 1) := Nat.fib_add_two
  rw [h2, show a + 1 + a + 1 = 2 * (a + 1) by ring] at h
  rw [h]; ring

lemma arx32519_d2_main_fib_w15_1 (t : Nat) :
    ∃ u, Nat.fib (6 * 2 ^ t) = 2 ^ (t + 3) * u ∧ u % 2 = 1 := by
  induction t with
  | zero => exact ⟨1, by first | rfl | decide | norm_num [Nat.fib_add_two], rfl⟩
  | succ t ih =>
    obtain ⟨u, hu, hu2⟩ := ih
    have hP : 0 < 2 ^ t := pow_pos (by norm_num) t
    obtain ⟨a, ha⟩ : ∃ a, a + 1 = 6 * 2 ^ t := ⟨6 * 2 ^ t - 1, by omega⟩
    have hx : Nat.fib (a + 1) = 2 ^ (t + 3) * u := by rw [ha]; exact hu
    have hy : Nat.fib a % 2 = 1 := by
      have hc : Nat.gcd (Nat.fib a) (Nat.fib (a + 1)) = 1 := Nat.fib_coprime_fib_succ a
      by_contra hne
      have h1 : 2 ∣ Nat.fib a := by omega
      have h2 : 2 ∣ Nat.fib (a + 1) := by
        rw [hx]; exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) u
      have h3 := Nat.dvd_gcd h1 h2
      rw [hc] at h3
      omega
    refine ⟨u * (2 ^ (t + 2) * u + Nat.fib a), ?_, ?_⟩
    · have e : 6 * 2 ^ (t + 1) = 2 * (a + 1) := by rw [ha]; ring
      rw [e, arx32519_d2_dbl_w15_1, hx]; ring
    · have hw : 2 ∣ 2 ^ (t + 2) * u := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) u
      generalize 2 ^ (t + 2) * u = w at hw
      have hwy : (w + Nat.fib a) % 2 = 1 := by omega
      rw [Nat.mul_mod, hu2, hwy] <;> norm_num

lemma arx32519_d2_half_not_w15_1 (t : Nat) : ¬ 2 ^ (t + 3) ∣ Nat.fib (3 * 2 ^ t) := by
  intro h
  obtain ⟨u, hu, hu2⟩ := arx32519_d2_main_fib_w15_1 t
  have hP : 0 < 2 ^ t := pow_pos (by norm_num) t
  obtain ⟨a, ha⟩ : ∃ a, a + 1 = 3 * 2 ^ t := ⟨3 * 2 ^ t - 1, by omega⟩
  obtain ⟨c, hc⟩ := h
  have hx : Nat.fib (a + 1) = 2 ^ (t + 3) * c := by rw [ha]; exact hc
  have e : 6 * 2 ^ t = 2 * (a + 1) := by rw [ha]; ring
  have key : Nat.fib (6 * 2 ^ t) = 2 ^ (t + 3) * (2 * (c * (2 ^ (t + 2) * c + Nat.fib a))) := by
    rw [e, arx32519_d2_dbl_w15_1, hx]; ring
  rw [hu] at key
  have hpos : 0 < 2 ^ (t + 3) := pow_pos (by norm_num) _
  have := Nat.eq_of_mul_eq_mul_left hpos key
  omega

lemma arx32519_d2_three_dvd_w15_1 (r : Nat) (h : 2 ∣ Nat.fib r) : 3 ∣ r := by
  have h2 : 2 ∣ Nat.gcd (Nat.fib 3) (Nat.fib r) :=
    Nat.dvd_gcd ⟨1, by first | rfl | decide | norm_num [Nat.fib_add_two]⟩ h
  rw [← Nat.fib_gcd] at h2
  rcases (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_left 3 r) with h1 | h3
  · rw [h1, Nat.fib_one] at h2; omega
  · have := Nat.gcd_dvd_right 3 r
    rw [h3] at this
    exact this

lemma arx32519_d2_other_w15_1 (t j : Nat) (hj1 : 1 ≤ j) (hj2 : j < 12 * 2 ^ t)
    (hjm : j ≠ 6 * 2 ^ t) : ¬ 2 ^ (t + 3) ∣ Nat.fib j := by
  intro h
  obtain ⟨u, hu, _⟩ := arx32519_d2_main_fib_w15_1 t
  have hm : 2 ^ (t + 3) ∣ Nat.fib (6 * 2 ^ t) := ⟨u, hu⟩
  have hg : 2 ^ (t + 3) ∣ Nat.fib (Nat.gcd j (6 * 2 ^ t)) := by
    rw [Nat.fib_gcd]; exact Nat.dvd_gcd h hm
  have hP : 0 < 2 ^ t := pow_pos (by norm_num) t
  have hrj : Nat.gcd j (6 * 2 ^ t) ∣ j := Nat.gcd_dvd_left _ _
  have hrm : Nat.gcd j (6 * 2 ^ t) ∣ 6 * 2 ^ t := Nat.gcd_dvd_right _ _
  generalize Nat.gcd j (6 * 2 ^ t) = r at hg hrj hrm
  have h2 : 2 ∣ Nat.fib r := (dvd_pow_self 2 (by omega)).trans hg
  obtain ⟨s, rfl⟩ := arx32519_d2_three_dvd_w15_1 r h2
  have e6 : 6 * 2 ^ t = 3 * 2 ^ (t + 1) := by ring
  rw [e6] at hrm
  have hs : s ∣ 2 ^ (t + 1) := (mul_dvd_mul_iff_left (by norm_num : (3 : Nat) ≠ 0)).mp hrm
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hs
  rcases Nat.lt_or_ge i (t + 1) with hit | hit
  · have hd : 3 * 2 ^ i ∣ 3 * 2 ^ t := mul_dvd_mul_left 3 (pow_dvd_pow 2 (by omega))
    exact arx32519_d2_half_not_w15_1 t
      (hg.trans (by first | exact Nat.fib_dvd _ _ hd | exact Nat.fib_dvd hd))
  · obtain rfl : i = t + 1 := by omega
    obtain ⟨q, hq⟩ := hrj
    have hq' : j = 6 * 2 ^ t * q := by rw [hq]; ring
    rcases Nat.lt_or_ge q 2 with hq2 | hq2
    · interval_cases q <;> omega
    · have : 6 * 2 ^ t * 2 ≤ 6 * 2 ^ t * q := Nat.mul_le_mul_left _ hq2
      omega

lemma arx32519_d2_v_main_w15_1 (t : Nat) : padicValNat 2 (Nat.fib (6 * 2 ^ t)) = t + 3 := by
  obtain ⟨u, hu, hu2⟩ := arx32519_d2_main_fib_w15_1 t
  have hu0 : u ≠ 0 := by omega
  have hnd : ¬ 2 ∣ u := by omega
  rw [hu, padicValNat.mul (pow_ne_zero _ (by norm_num)) hu0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hnd] <;> simp

lemma arx32519_d2_v_other_w15_1 (t j : Nat) (hj1 : 1 ≤ j) (hj2 : j < 12 * 2 ^ t)
    (hjm : j ≠ 6 * 2 ^ t) : padicValNat 2 (Nat.fib j) ≤ t + 2 := by
  have h0 : Nat.fib j ≠ 0 := (Nat.fib_pos.mpr (by omega)).ne'
  by_contra hc
  exact arx32519_d2_other_w15_1 t j hj1 hj2 hjm ((padicValNat_dvd_iff_le h0).mpr (by omega))

lemma arx32519_d2_dec_w15_1 (n k i : Nat) (hi : i < n) :
    padicValNat 2 (L n k / fib (i + 1) ^ k) + k * padicValNat 2 (fib (i + 1))
      = padicValNat 2 (L n k) ∧ L n k / fib (i + 1) ^ k ≠ 0 := by
  have hm := arx32519_d2_div_mul_w15_1 n k i hi
  have hL : L n k ≠ 0 := (arx32519_d2_L_pos_w15_1 n k).ne'
  have hf : fib (i + 1) ≠ 0 := by
    rw [arx32519_d2_fib_eq_w15_1]; exact (Nat.fib_pos.mpr (by omega)).ne'
  have hT : L n k / fib (i + 1) ^ k ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hm; exact hL hm.symm
  refine ⟨?_, hT⟩
  have hpw : padicValNat 2 (fib (i + 1) ^ k) = k * padicValNat 2 (fib (i + 1)) := by
    first
      | exact padicValNat.pow k hf
      | exact padicValNat.pow hf
      | exact padicValNat.pow (n := k) hf
      | simp [padicValNat.pow, hf]
  have hv := congrArg (padicValNat 2) hm
  rw [padicValNat.mul hT (pow_ne_zero _ hf), hpw] at hv
  exact hv

lemma arx32519_d2_hv_w15_1 (i : Nat) :
    padicValNat 2 (fib (i + 1)) = padicValNat 2 (Nat.fib (i + 1)) := by
  rw [arx32519_d2_fib_eq_w15_1]

lemma arx32519_d2_h2_w15_1 (n k t : Nat) (hk : 1 ≤ k) (hlo : 6 * 2 ^ t ≤ n) (hhi : n < 12 * 2 ^ t) :
    padicValNat 2 (S n k) + k * (t + 3) ≤ padicValNat 2 (L n k) := by
  have hP : 0 < 2 ^ t := pow_pos (by norm_num) t
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 + 1 = 6 * 2 ^ t := ⟨6 * 2 ^ t - 1, by omega⟩
  have hi0n : i0 < n := by omega
  obtain ⟨h0e, h0T⟩ := arx32519_d2_dec_w15_1 n k i0 hi0n
  have hv0 : padicValNat 2 (fib (i0 + 1)) = t + 3 := by
    rw [arx32519_d2_hv_w15_1, hi0, arx32519_d2_v_main_w15_1]
  rw [hv0] at h0e
  obtain ⟨e, he⟩ : ∃ e, padicValNat 2 (L n k / fib (i0 + 1) ^ k) = e := ⟨_, rfl⟩
  have hnot0 : ¬ 2 ^ (e + 1) ∣ L n k / fib (i0 + 1) ^ k := by
    rw [padicValNat_dvd_iff_le h0T]; omega
  have hoth : ∀ j, j < n → j ≠ i0 → 2 ^ (e + 1) ∣ L n k / fib (j + 1) ^ k := by
    intro j hj hji
    obtain ⟨hje, hjT⟩ := arx32519_d2_dec_w15_1 n k j hj
    have hb : padicValNat 2 (fib (j + 1)) ≤ t + 2 := by
      rw [arx32519_d2_hv_w15_1]
      exact arx32519_d2_v_other_w15_1 t (j + 1) (by omega) (by omega) (by omega)
    have hkb : k * padicValNat 2 (fib (j + 1)) ≤ k * (t + 2) := Nat.mul_le_mul_left k hb
    have hk3 : k * (t + 3) = k * (t + 2) + k := by ring
    rw [padicValNat_dvd_iff_le hjT]
    omega
  have hS := arx32519_d2_S_not_dvd_w15_1 n k i0 (2 ^ (e + 1)) hi0n hnot0 hoth
  have hS0 : S n k ≠ 0 := by
    intro h0; rw [h0] at hS; exact hS (dvd_zero _)
  have hSv : padicValNat 2 (S n k) ≤ e := by
    by_contra hc
    exact hS ((padicValNat_dvd_iff_le hS0).mpr (by omega))
  omega

instance arx32519_d3_fact3_w15_1 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem arx32519_d3_fib_four_w15_1 : Nat.fib 4 = 3 := by
  decide

theorem arx32519_d3_three_dvd_fib_iff_w15_1 (j : Nat) : 3 ∣ Nat.fib j ↔ 4 ∣ j := by
  constructor
  · intro h
    have h' : Nat.fib 4 ∣ Nat.fib j := by rw [arx32519_d3_fib_four_w15_1]; exact h
    have hg : Nat.fib (Nat.gcd 4 j) = Nat.fib 4 := by
      rw [Nat.fib_gcd]; exact Nat.gcd_eq_left h'
    have hd : Nat.gcd 4 j ∣ 4 := Nat.gcd_dvd_left 4 j
    have hle : Nat.gcd 4 j ≤ 4 := Nat.le_of_dvd (by norm_num) hd
    have hj : Nat.gcd 4 j ∣ j := Nat.gcd_dvd_right 4 j
    generalize Nat.gcd 4 j = g at hg hd hle hj
    interval_cases g
    · rw [arx32519_d3_fib_four_w15_1, Nat.fib_zero] at hg; omega
    · rw [arx32519_d3_fib_four_w15_1, Nat.fib_one] at hg; omega
    · rw [arx32519_d3_fib_four_w15_1, Nat.fib_two] at hg; omega
    · omega
    · exact hj
  · intro h
    rw [← arx32519_d3_fib_four_w15_1]
    exact Nat.fib_dvd 4 j h

theorem arx32519_d3_triple_w15_1 (b : Nat) :
    Nat.fib (3 * (b + 1)) = Nat.fib (b + 1) *
      (3 * Nat.fib b ^ 2 + 3 * Nat.fib b * Nat.fib (b + 1) + 2 * Nat.fib (b + 1) ^ 2) := by
  have e1 := Nat.fib_add (b + 1) b
  have e2 := Nat.fib_add (b + 1) (b + 1)
  have e3 := Nat.fib_add (2 * b + 2) b
  have e4 : Nat.fib (b + 1 + 1) = Nat.fib b + Nat.fib (b + 1) := Nat.fib_add_two
  have k1 : b + 1 + b + 1 = 2 * b + 2 := by ring
  have k2 : b + 1 + (b + 1) + 1 = 2 * b + 2 + 1 := by ring
  have k3 : 2 * b + 2 + b + 1 = 3 * (b + 1) := by ring
  rw [k1] at e1
  rw [k2] at e2
  rw [k3] at e3
  rw [e3, e1, e2, e4]
  ring

theorem arx32519_d3_step_w15_1 (b t : Nat) (h1 : 3 ^ (t + 1) ∣ Nat.fib (b + 1))
    (h2 : ¬ 3 ^ (t + 2) ∣ Nat.fib (b + 1)) :
    3 ^ (t + 2) ∣ Nat.fib (3 * (b + 1)) ∧ ¬ 3 ^ (t + 3) ∣ Nat.fib (3 * (b + 1)) := by
  obtain ⟨r, hr⟩ := h1
  have hr3 : ¬ 3 ∣ r := by
    rintro ⟨s, hs⟩
    apply h2
    exact ⟨s, by rw [hr, hs]; ring⟩
  have hx3 : 3 ∣ Nat.fib (b + 1) := by
    rw [hr]; exact Dvd.dvd.mul_right (dvd_pow_self 3 (Nat.succ_ne_zero t)) r
  have hw3 : ¬ 3 ∣ Nat.fib b := by
    intro hw
    have hc := Nat.fib_coprime_fib_succ b
    have h3 : 3 ∣ Nat.gcd (Nat.fib b) (Nat.fib (b + 1)) := Nat.dvd_gcd hw hx3
    rw [hc.gcd_eq_one] at h3
    omega
  obtain ⟨u, hu⟩ := hx3
  have hG3 : ¬ 3 ∣ (Nat.fib b ^ 2 + 3 * Nat.fib b * u + 6 * u ^ 2) := by
    intro hg
    apply hw3
    have h3 : 3 ∣ Nat.fib b ^ 2 := by
      have e' : Nat.fib b ^ 2 + 3 * Nat.fib b * u + 6 * u ^ 2
          = Nat.fib b ^ 2 + 3 * (Nat.fib b * u + 2 * u ^ 2) := by ring
      rw [e'] at hg
      generalize Nat.fib b ^ 2 = A at hg ⊢
      generalize Nat.fib b * u + 2 * u ^ 2 = B at hg
      omega
    exact Nat.prime_three.dvd_of_dvd_pow h3
  have e : 3 * Nat.fib b ^ 2 + 3 * Nat.fib b * Nat.fib (b + 1) + 2 * Nat.fib (b + 1) ^ 2
      = 3 * (Nat.fib b ^ 2 + 3 * Nat.fib b * u + 6 * u ^ 2) := by
    rw [hu]; ring
  have hF : Nat.fib (3 * (b + 1))
      = 3 ^ (t + 2) * (r * (Nat.fib b ^ 2 + 3 * Nat.fib b * u + 6 * u ^ 2)) := by
    rw [arx32519_d3_triple_w15_1 b, e, hr]; ring
  have hrG : ¬ 3 ∣ r * (Nat.fib b ^ 2 + 3 * Nat.fib b * u + 6 * u ^ 2) :=
    fun h => (Nat.prime_three.dvd_mul.mp h).elim hr3 hG3
  refine ⟨⟨_, hF⟩, ?_⟩
  intro h
  rw [hF, show (3 : Nat) ^ (t + 3) = 3 ^ (t + 2) * 3 by ring] at h
  exact hrG ((mul_dvd_mul_iff_left (pow_ne_zero (t + 2) (by norm_num : (3 : Nat) ≠ 0))).mp h)

theorem arx32519_d3_pow_main_w15_1 (t : Nat) :
    3 ^ (t + 1) ∣ Nat.fib (4 * 3 ^ t) ∧ ¬ 3 ^ (t + 2) ∣ Nat.fib (4 * 3 ^ t) := by
  induction t with
  | zero =>
    rw [pow_zero, mul_one, arx32519_d3_fib_four_w15_1]
    decide
  | succ t ih =>
    obtain ⟨b, hb⟩ : ∃ b, 4 * 3 ^ t = b + 1 :=
      ⟨4 * 3 ^ t - 1, by
        have := pow_pos (by norm_num : (0 : Nat) < 3) t
        omega⟩
    have e : 4 * 3 ^ (t + 1) = 3 * (b + 1) := by rw [← hb]; ring
    rw [hb] at ih
    rw [e]
    exact arx32519_d3_step_w15_1 b t ih.1 ih.2

theorem arx32519_d3_block_identity_w15_1 (a : Nat) :
    Nat.fib (2 * a) = Nat.fib a * (2 * Nat.fib (a + 1) - Nat.fib a) :=
  Nat.fib_two_mul a

theorem arx32519_d3_block_M_mod_w15_1 (a : Nat) (h0 : Nat.fib a % 3 = 0)
    (h2 : Nat.fib (a + 1) % 3 = 2) :
    (2 * Nat.fib (a + 1) - Nat.fib a) % 3 = 1 := by
  have hle : Nat.fib a ≤ Nat.fib (a + 1) := Nat.fib_le_fib_succ
  omega

lemma arx32519_d3_v_fib_a_w15_1 (s : Nat) : padicValNat 3 (Nat.fib (4 * 3 ^ s)) = s + 1 := by
  have hpos : Nat.fib (4 * 3 ^ s) ≠ 0 := by
    apply Nat.pos_iff_ne_zero.mp
    apply Nat.fib_pos.mpr
    have := pow_pos (by norm_num : (0 : Nat) < 3) s
    omega
  obtain ⟨h1, h2⟩ := arx32519_d3_pow_main_w15_1 s
  rw [padicValNat_dvd_iff_le hpos] at h1 h2
  omega

lemma arx32519_d3_rank_w15_1 (s j : Nat) (h : 3 ^ (s + 1) ∣ Nat.fib j) : 4 * 3 ^ s ∣ j := by
  have h3 : 3 ∣ Nat.fib j := (dvd_pow_self 3 (Nat.succ_ne_zero s)).trans h
  have h4j : 4 ∣ j := (arx32519_d3_three_dvd_fib_iff_w15_1 j).mp h3
  have hg : Nat.fib (Nat.gcd (4 * 3 ^ s) j) = Nat.gcd (Nat.fib (4 * 3 ^ s)) (Nat.fib j) :=
    Nat.fib_gcd _ _
  have hgd : 3 ^ (s + 1) ∣ Nat.fib (Nat.gcd (4 * 3 ^ s) j) := by
    rw [hg]; exact Nat.dvd_gcd (arx32519_d3_pow_main_w15_1 s).1 h
  have h4g : 4 ∣ Nat.gcd (4 * 3 ^ s) j := Nat.dvd_gcd (dvd_mul_right 4 _) h4j
  obtain ⟨g', hg'⟩ := h4g
  have hga : Nat.gcd (4 * 3 ^ s) j ∣ 4 * 3 ^ s := Nat.gcd_dvd_left _ _
  have hgj : Nat.gcd (4 * 3 ^ s) j ∣ j := Nat.gcd_dvd_right _ _
  rw [hg'] at hga hgj hgd
  have hg'd : g' ∣ 3 ^ s := (mul_dvd_mul_iff_left (by norm_num : (4 : Nat) ≠ 0)).mp hga
  obtain ⟨v, hv, hvg⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hg'd
  rw [hvg] at hgj hgd
  rcases Nat.lt_or_ge v s with hlt | hge
  · exfalso
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have hdv : 4 * 3 ^ v ∣ 4 * 3 ^ t :=
      Nat.mul_dvd_mul_left 4 (Nat.pow_dvd_pow 3 (by omega))
    have hf : Nat.fib (4 * 3 ^ v) ∣ Nat.fib (4 * 3 ^ t) := Nat.fib_dvd _ _ hdv
    exact (arx32519_d3_pow_main_w15_1 t).2 (hgd.trans hf)
  · have hvs : v = s := by omega
    rw [hvs] at hgj
    exact hgj

lemma arx32519_d3_other_w15_1 (s n j : Nat) (hhi : n < 12 * 3 ^ s) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (ha : j ≠ 4 * 3 ^ s) (h2a : j ≠ 2 * (4 * 3 ^ s)) : ¬ 3 ^ (s + 1) ∣ Nat.fib j := by
  intro h
  obtain ⟨c, hc⟩ := arx32519_d3_rank_w15_1 s j h
  have hc3 : c < 3 := by
    by_contra hc3
    have hm : 4 * 3 ^ s * 3 ≤ 4 * 3 ^ s * c := Nat.mul_le_mul (le_refl _) (by omega)
    rw [← hc] at hm
    omega
  interval_cases c <;> omega

lemma arx32519_d3_fib_period_w15_1 (m : Nat) : Nat.fib (m + 8) % 3 = Nat.fib m % 3 := by
  have e7 : Nat.fib 7 = 13 := by decide
  have e8 : Nat.fib (7 + 1) = 21 := by decide
  have h : Nat.fib (m + 8) = Nat.fib m * 13 + Nat.fib (m + 1) * 21 := by
    rw [show m + 8 = m + 7 + 1 by ring, Nat.fib_add, e7, e8]
  omega

lemma arx32519_d3_fib_mod_five_w15_1 (q : Nat) : Nat.fib (8 * q + 5) % 3 = 2 := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [show 8 * (q + 1) + 5 = (8 * q + 5) + 8 by ring, arx32519_d3_fib_period_w15_1]
    exact ih

lemma arx32519_d3_fib_a_succ_mod_w15_1 (s : Nat) : Nat.fib (4 * 3 ^ s + 1) % 3 = 2 := by
  have ho : 3 ^ s % 2 = 1 := by
    rw [Nat.pow_mod]; norm_num
  obtain ⟨q, hq⟩ : ∃ q, 4 * 3 ^ s + 1 = 8 * q + 5 := ⟨3 ^ s / 2, by omega⟩
  rw [hq]
  exact arx32519_d3_fib_mod_five_w15_1 q

lemma arx32519_d3_L_succ_w15_1 (n k : Nat) : L (n + 1) k = L n k * fib (n + 1) ^ k := rfl

lemma arx32519_d3_fib_eq_w15_1 : ∀ n, fib n = Nat.fib n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    show fib n + fib (n + 1) = Nat.fib (n + 2)
    rw [Nat.fib_add_two, arx32519_d3_fib_eq_w15_1 n, arx32519_d3_fib_eq_w15_1 (n + 1)]

lemma arx32519_d3_fib_ne_w15_1 (i : Nat) : fib (i + 1) ≠ 0 := by
  rw [arx32519_d3_fib_eq_w15_1]
  exact (Nat.fib_pos.mpr (Nat.succ_pos i)).ne'

lemma arx32519_d3_L_pos_w15_1 (n k : Nat) : 0 < L n k := by
  induction n with
  | zero => show 0 < 1; omega
  | succ n ih =>
    rw [arx32519_d3_L_succ_w15_1]
    exact Nat.mul_pos ih (pow_pos (Nat.pos_of_ne_zero (arx32519_d3_fib_ne_w15_1 n)) k)

lemma arx32519_d3_fib_pow_dvd_L_w15_1 (k : Nat) : ∀ n i, i < n → fib (i + 1) ^ k ∣ L n k := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [arx32519_d3_L_succ_w15_1]
    by_cases h : i < n
    · exact Dvd.dvd.mul_right (ih i h) _
    · have h' : i = n := by omega
      rw [h']
      exact dvd_mul_left _ _

lemma arx32519_d3_div_mul_w15_1 (n k i : Nat) (hi : i < n) :
    L n k / fib (i + 1) ^ k * fib (i + 1) ^ k = L n k :=
  Nat.div_mul_cancel (arx32519_d3_fib_pow_dvd_L_w15_1 k n i hi)

lemma arx32519_d3_list_sum_range_w15_1 (f : Nat → Nat) :
    ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

lemma arx32519_d3_S_eq_sum_w15_1 (n k : Nat) :
    S n k = ∑ i ∈ Finset.range n, L n k / fib (i + 1) ^ k :=
  arx32519_d3_list_sum_range_w15_1 (fun i => L n k / fib (i + 1) ^ k) n

lemma arx32519_d3_T_ne_w15_1 (n k i : Nat) (hi : i < n) : L n k / fib (i + 1) ^ k ≠ 0 := by
  intro h
  have := arx32519_d3_div_mul_w15_1 n k i hi
  rw [h, zero_mul] at this
  exact (arx32519_d3_L_pos_w15_1 n k).ne' this.symm

lemma arx32519_d3_block_w15_1 {ι : Type*} [DecidableEq ι] (s B : Finset ι) (hB : B ⊆ s)
    (f : ι → Nat) (q : Nat) (hblk : ¬ q ∣ ∑ j ∈ B, f j)
    (ho : ∀ j ∈ s, j ∉ B → q ∣ f j) : ¬ q ∣ ∑ j ∈ s, f j := by
  rw [← Finset.sum_sdiff hB]
  intro h
  have hrest : q ∣ ∑ j ∈ s \ B, f j :=
    Finset.dvd_sum (fun j hj => ho j (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hj).2)
  exact hblk ((Nat.dvd_add_right hrest).mp h)

lemma arx32519_d3_S_block_w15_1 (n k q : Nat) (B : Finset Nat) (hB : ∀ i ∈ B, i < n)
    (hblk : ¬ q ∣ ∑ i ∈ B, L n k / fib (i + 1) ^ k)
    (ho : ∀ i, i < n → i ∉ B → q ∣ L n k / fib (i + 1) ^ k) : ¬ q ∣ S n k := by
  rw [arx32519_d3_S_eq_sum_w15_1]
  exact arx32519_d3_block_w15_1 (Finset.range n) B (fun i hi => Finset.mem_range.mpr (hB i hi)) _ q
    hblk (fun i hi hni => ho i (Finset.mem_range.mp hi) hni)

lemma arx32519_d3_vL_w15_1 (n k i : Nat) (hi : i < n) :
    padicValNat 3 (L n k) =
      padicValNat 3 (L n k / fib (i + 1) ^ k) + k * padicValNat 3 (fib (i + 1)) := by
  conv_lhs => rw [← arx32519_d3_div_mul_w15_1 n k i hi]
  rw [padicValNat.mul (arx32519_d3_T_ne_w15_1 n k i hi) (pow_ne_zero k (arx32519_d3_fib_ne_w15_1 i)),
    padicValNat.pow]

lemma arx32519_d3_other_dvd_w15_1 (n k s e i : Nat) (hk : 1 ≤ k) (hhi : n < 12 * 3 ^ s)
    (hi : i < n) (ha : i + 1 ≠ 4 * 3 ^ s) (h2a : i + 1 ≠ 2 * (4 * 3 ^ s))
    (hL : padicValNat 3 (L n k) = e + k * (s + 1)) :
    3 ^ (e + 1) ∣ L n k / fib (i + 1) ^ k := by
  have hnd : ¬ 3 ^ (s + 1) ∣ fib (i + 1) := by
    rw [arx32519_d3_fib_eq_w15_1]
    exact arx32519_d3_other_w15_1 s n (i + 1) hhi (by omega) (by omega) ha h2a
  have hv : padicValNat 3 (fib (i + 1)) ≤ s := by
    rw [padicValNat_dvd_iff_le (arx32519_d3_fib_ne_w15_1 i)] at hnd
    omega
  have hLi := arx32519_d3_vL_w15_1 n k i hi
  rw [padicValNat_dvd_iff_le (arx32519_d3_T_ne_w15_1 n k i hi)]
  have hkv : k * padicValNat 3 (fib (i + 1)) ≤ k * s := Nat.mul_le_mul (le_refl k) hv
  have hks : k * (s + 1) = k * s + k := by ring
  omega

theorem arx32519_d3_h3_w15_1 (n k s : Nat) (hk : 1 ≤ k) (hlo : 4 * 3 ^ s ≤ n)
    (hhi : n < 12 * 3 ^ s) :
    padicValNat 3 (S n k) + k * (s + 1) ≤ padicValNat 3 (L n k) := by
  have hP : 0 < 3 ^ s := pow_pos (by norm_num) s
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = 4 * 3 ^ s := ⟨4 * 3 ^ s - 1, by omega⟩
  have hmn : m < n := by omega
  have hfa : padicValNat 3 (fib (m + 1)) = s + 1 := by
    rw [arx32519_d3_fib_eq_w15_1, hm]
    exact arx32519_d3_v_fib_a_w15_1 s
  have hLm := arx32519_d3_vL_w15_1 n k m hmn
  rw [hfa] at hLm
  have hSne : S n k ≠ 0 := by
    rw [arx32519_d3_S_eq_sum_w15_1]
    intro h0
    exact arx32519_d3_T_ne_w15_1 n k m hmn
      ((Finset.sum_eq_zero_iff.mp h0) m (Finset.mem_range.mpr hmn))
  suffices hns : ¬ 3 ^ (padicValNat 3 (L n k / fib (m + 1) ^ k) + 1) ∣ S n k by
    rw [padicValNat_dvd_iff_le hSne] at hns
    omega
  rcases Nat.lt_or_ge n (2 * (4 * 3 ^ s)) with h1 | h2
  · refine arx32519_d3_S_block_w15_1 n k _ {m} ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_singleton] at hi
      omega
    · rw [Finset.sum_singleton]
      exact pow_succ_padicValNat_not_dvd (arx32519_d3_T_ne_w15_1 n k m hmn)
    · intro i hi hni
      have hne : i ≠ m := fun h => hni (Finset.mem_singleton.mpr h)
      exact arx32519_d3_other_dvd_w15_1 n k s _ i hk hhi hi (by omega) (by omega) hLm
  · obtain ⟨m2, hm2⟩ : ∃ m2, m2 + 1 = 2 * (4 * 3 ^ s) := ⟨2 * (4 * 3 ^ s) - 1, by omega⟩
    have hm2n : m2 < n := by omega
    have hmm2 : m ≠ m2 := by omega
    have hM3 : (2 * Nat.fib (4 * 3 ^ s + 1) - Nat.fib (4 * 3 ^ s)) % 3 = 1 := by
      apply arx32519_d3_block_M_mod_w15_1
      · obtain ⟨c, hc⟩ := (dvd_pow_self 3 (Nat.succ_ne_zero s)).trans (arx32519_d3_pow_main_w15_1 s).1
        omega
      · exact arx32519_d3_fib_a_succ_mod_w15_1 s
    generalize hMdef : 2 * Nat.fib (4 * 3 ^ s + 1) - Nat.fib (4 * 3 ^ s) = M at hM3
    have hfib2 : fib (m2 + 1) = fib (m + 1) * M := by
      rw [arx32519_d3_fib_eq_w15_1, arx32519_d3_fib_eq_w15_1, hm2, hm, arx32519_d3_block_identity_w15_1, hMdef]
    have hrel : L n k / fib (m + 1) ^ k = L n k / fib (m2 + 1) ^ k * M ^ k := by
      have e1 := arx32519_d3_div_mul_w15_1 n k m hmn
      have e2 := arx32519_d3_div_mul_w15_1 n k m2 hm2n
      generalize L n k / fib (m2 + 1) ^ k = T2 at e2 ⊢
      generalize L n k / fib (m + 1) ^ k = T1 at e1 ⊢
      rw [hfib2, mul_pow] at e2
      apply Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_ne_zero (arx32519_d3_fib_ne_w15_1 m)) k)
      rw [e1, ← e2]
      ring
    have hMk : ¬ 3 ∣ M ^ k := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.pow_mod, hM3]
      norm_num
    have hMk1 : ¬ 3 ∣ M ^ k + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hM3]
      norm_num
    refine arx32519_d3_S_block_w15_1 n k _ {m, m2} ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_insert, Finset.mem_singleton] at hi
      omega
    · rw [Finset.sum_pair hmm2, hrel]
      have hT2 := arx32519_d3_T_ne_w15_1 n k m2 hm2n
      have hMne : M ^ k ≠ 0 := by
        intro h
        apply hMk
        rw [h]
        exact dvd_zero 3
      have hne1 : M ^ k + 1 ≠ 0 := by omega
      have hv1 : padicValNat 3 (L n k / fib (m2 + 1) ^ k * M ^ k)
          = padicValNat 3 (L n k / fib (m2 + 1) ^ k) := by
        rw [padicValNat.mul hT2 hMne, padicValNat.eq_zero_of_not_dvd hMk, add_zero]
      rw [hv1]
      have hfac : L n k / fib (m2 + 1) ^ k * M ^ k + L n k / fib (m2 + 1) ^ k
          = L n k / fib (m2 + 1) ^ k * (M ^ k + 1) := by ring
      rw [hfac]
      have hv2 : padicValNat 3 (L n k / fib (m2 + 1) ^ k * (M ^ k + 1))
          = padicValNat 3 (L n k / fib (m2 + 1) ^ k) := by
        rw [padicValNat.mul hT2 hne1, padicValNat.eq_zero_of_not_dvd hMk1, add_zero]
      have hnd := pow_succ_padicValNat_not_dvd (p := 3) (mul_ne_zero hT2 hne1)
      rwa [hv2] at hnd
    · intro i hi hni
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
      exact arx32519_d3_other_dvd_w15_1 n k s _ i hk hhi hi (by omega) (by omega) hLm

lemma arx32519_bn_win2 (n : Nat) (hn : 6 ≤ n) : ∃ t, 6 * 2 ^ t ≤ n ∧ n < 12 * 2 ^ t := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 12
    · exact ⟨0, by rw [pow_zero]; omega⟩
    · obtain ⟨t, h1, h2⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨t + 1, ?_⟩
      rw [pow_succ]
      generalize 2 ^ t = P at h1 h2 ⊢
      omega

lemma arx32519_bn_win3 (n : Nat) (hn : 4 ≤ n) : ∃ s, 4 * 3 ^ s ≤ n ∧ n < 12 * 3 ^ s := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 12
    · exact ⟨0, by rw [pow_zero]; omega⟩
    · obtain ⟨s, h1, h2⟩ := ih (n / 3) (by omega) (by omega)
      refine ⟨s + 1, ?_⟩
      rw [pow_succ]
      generalize 3 ^ s = P at h1 h2 ⊢
      omega

lemma arx32519_bn_big (k n : Nat) (hk : 3 ≤ k) (hn : 6 ≤ n) : ¬ (S n k ∣ n ^ k * L n k) := by
  obtain ⟨t, ht1, ht2⟩ := arx32519_bn_win2 n hn
  obtain ⟨s, hs1, hs2⟩ := arx32519_bn_win3 n (by omega)
  have hsize : 2 * n < 3 * 2 ^ (t + 3) := by
    have e : 2 ^ (t + 3) = 2 ^ t * 8 := by rw [pow_add]; norm_num
    rw [e]
    generalize 2 ^ t = P at ht2 ⊢
    omega
  exact arx32519_gq_reduction_w15_1 n k t (s + 1) (by omega) (by omega) (by omega) hsize
    (arx32519_d2_h2_w15_1 n k t (by omega) ht1 ht2) (arx32519_d3_h3_w15_1 n k s (by omega) hs1 hs2)

end OMA.S_arxiv_2611_32519
end _Lib_w15_1_big_n_close

-- Verified from w16-2-oma_solution_assembly (oma_solution_assembly)
section _Lib_w16_2_oma_solution_assembly
namespace OMA.S_arxiv_2611_32519

lemma arx32519_fib_one_w16 : fib 1 = 1 := rfl

lemma arx32519_fib_two_w16 : fib 2 = 1 := rfl

lemma arx32519_L_one_w16 (k : Nat) : L 1 k = 1 := by
  show L 0 k * fib 1 ^ k = 1
  simp [L, arx32519_fib_one_w16]

lemma arx32519_L_two_w16 (k : Nat) : L 2 k = 1 := by
  show L 1 k * fib 2 ^ k = 1
  rw [arx32519_L_one_w16, arx32519_fib_two_w16]
  simp

lemma arx32519_S_one_w16 (k : Nat) : S 1 k = 1 := by
  simp [S, arx32519_L_one_w16, arx32519_fib_one_w16]

lemma arx32519_S_two_w16 (k : Nat) : S 2 k = 2 := by
  simp [S, List.range_succ, arx32519_L_two_w16, arx32519_fib_one_w16, arx32519_fib_two_w16]

theorem arx32519_if_direction_w16 (k : Nat) (hk : 1 ≤ k) (n : Nat) (h : n = 1 ∨ n = 2) :
    S n k ∣ n ^ k * L n k := by
  rcases h with rfl | rfl
  · rw [arx32519_S_one_w16]
    exact one_dvd _
  · rw [arx32519_S_two_w16, arx32519_L_two_w16, mul_one]
    exact dvd_pow_self 2 (by omega)

lemma arx32519_sn3_fib3_w16 : fib 3 = 2 := rfl

lemma arx32519_sn3_L_w16 (k : Nat) : L 3 k = 2 ^ k := by
  have h : L 3 k = 1 * fib 1 ^ k * fib 2 ^ k * fib 3 ^ k := rfl
  rw [h]
  simp only [arx32519_fib_one_w16, arx32519_fib_two_w16, arx32519_sn3_fib3_w16, one_pow,
    Nat.one_mul]

lemma arx32519_sn3_range_w16 : List.range 3 = [0, 1, 2] := by
  first | rfl | decide | simp [List.range_succ]

lemma arx32519_sn3_S_w16 (k : Nat) : S 3 k = 2 ^ k + 2 ^ k + 1 := by
  have hd : 2 ^ k / 2 ^ k = 1 := Nat.div_self (pow_pos (by norm_num) k)
  unfold S
  rw [arx32519_sn3_range_w16]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.zero_add,
    Nat.reduceAdd, arx32519_fib_one_w16, arx32519_fib_two_w16, arx32519_sn3_fib3_w16,
    arx32519_sn3_L_w16, one_pow, Nat.div_one, Nat.add_zero, hd]
  ring

lemma arx32519_sn3_key_w16 (q r : Nat) (hr : r < 4) (h : 3 ^ (4 * q + r) % 16 = 1) :
    r = 0 ∧ 3 ^ (4 * q + r) % 5 = 1 := by
  have a16 : 81 ^ q % 16 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have a5 : 81 ^ q % 5 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have hc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · refine ⟨rfl, ?_⟩
    have e : 3 ^ (4 * q + 0) = 81 ^ q := by
      rw [pow_add, pow_mul]
      norm_num
    rw [e]
    exact a5
  · exfalso
    have e : 3 ^ (4 * q + 1) = 81 ^ q * 3 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [e] at h
    omega
  · exfalso
    have e : 3 ^ (4 * q + 2) = 81 ^ q * 9 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [e] at h
    omega
  · exfalso
    have e : 3 ^ (4 * q + 3) = 81 ^ q * 27 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [e] at h
    omega

lemma arx32519_sn_n3_w16 (k : Nat) (hk : 3 ≤ k) : ¬ (S 3 k ∣ 3 ^ k * L 3 k) := by
  intro h
  rw [arx32519_sn3_S_w16, arx32519_sn3_L_w16] at h
  have hnd : ¬ 2 ∣ 2 ^ k + 2 ^ k + 1 := by omega
  have c2 : Nat.Coprime (2 ^ k + 2 ^ k + 1) 2 :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd)
  have hc : Nat.Coprime (2 ^ k + 2 ^ k + 1) (2 ^ k) := Nat.Coprime.pow_right k c2
  have h' : 2 ^ k + 2 ^ k + 1 ∣ 3 ^ k := Nat.Coprime.dvd_of_dvd_mul_right hc h
  obtain ⟨m, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp h'
  have h16 : 16 ∣ 2 ^ k + 2 ^ k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have e : 2 ^ (j + 3) = 2 ^ j * 8 := by
      rw [pow_add]
      norm_num
    rw [e]
    omega
  have h3m : 3 ^ m % 16 = 1 := by omega
  have hm' : 3 ^ m = 3 ^ (4 * (m / 4) + m % 4) := by rw [Nat.div_add_mod]
  obtain ⟨_, h5⟩ := arx32519_sn3_key_w16 (m / 4) (m % 4) (Nat.mod_lt _ (by norm_num))
    (by rw [← hm']; exact h3m)
  rw [← hm'] at h5
  have h52 : 5 ∣ 2 ^ (k + 1) := by
    rw [pow_succ]
    omega
  have h52' : 5 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h52
  omega

lemma arx32519_sn4_fib4_w16 : fib 4 = 3 := rfl

lemma arx32519_sn4_L_w16 (k : Nat) : L 4 k = 2 ^ k * 3 ^ k := by
  have h : L 4 k = 1 * fib 1 ^ k * fib 2 ^ k * fib 3 ^ k * fib 4 ^ k := rfl
  rw [h]
  simp only [arx32519_fib_one_w16, arx32519_fib_two_w16, arx32519_sn3_fib3_w16,
    arx32519_sn4_fib4_w16, one_pow, Nat.one_mul]

lemma arx32519_sn4_range_w16 : List.range 4 = [0, 1, 2, 3] := by
  first | rfl | decide | simp [List.range_succ]

lemma arx32519_sn4_S_w16 (k : Nat) :
    S 4 k = 2 ^ k * 3 ^ k + 2 ^ k * 3 ^ k + 3 ^ k + 2 ^ k := by
  have h2 : 2 ^ k * 3 ^ k / 2 ^ k = 3 ^ k :=
    Nat.mul_div_cancel_left _ (pow_pos (by norm_num) k)
  have h3 : 2 ^ k * 3 ^ k / 3 ^ k = 2 ^ k :=
    Nat.mul_div_cancel _ (pow_pos (by norm_num) k)
  unfold S
  rw [arx32519_sn4_range_w16]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.zero_add,
    Nat.reduceAdd, arx32519_fib_one_w16, arx32519_fib_two_w16, arx32519_sn3_fib3_w16,
    arx32519_sn4_fib4_w16, arx32519_sn4_L_w16, one_pow, Nat.div_one, Nat.add_zero, h2, h3]
  ring

lemma arx32519_sn4_not2_w16 (k : Nat) (hk : 1 ≤ k) : ¬ 2 ∣ S 4 k := by
  have e2 : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  have o : 3 ^ k % 2 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  rw [arx32519_sn4_S_w16]
  revert e2 o
  generalize 2 ^ k * 3 ^ k = a
  generalize 3 ^ k = b
  generalize 2 ^ k = c
  intro e2 o h
  omega

lemma arx32519_sn4_not3_w16 (k : Nat) (hk : 1 ≤ k) : ¬ 3 ∣ S 4 k := by
  have e1 : 3 ∣ 2 ^ k * 3 ^ k := Dvd.dvd.mul_left (dvd_pow_self 3 (by omega)) _
  have e2 : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  have o : ¬ 3 ∣ 2 ^ k := by
    intro h3
    have : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
    omega
  rw [arx32519_sn4_S_w16]
  revert e1 e2 o
  generalize 2 ^ k * 3 ^ k = a
  generalize 3 ^ k = b
  generalize 2 ^ k = c
  intro e1 e2 o h
  omega

lemma arx32519_sn4_coprime_w16 (k : Nat) (hk : 1 ≤ k) :
    Nat.Coprime (S 4 k) (4 ^ k * L 4 k) := by
  rw [arx32519_sn4_L_w16]
  have c2 : Nat.Coprime (S 4 k) 2 :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (arx32519_sn4_not2_w16 k hk))
  have c3 : Nat.Coprime (S 4 k) 3 :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr
      (arx32519_sn4_not3_w16 k hk))
  have c4 : Nat.Coprime (S 4 k) 4 := by
    have c22 : Nat.Coprime (S 4 k) (2 * 2) := Nat.Coprime.mul_right c2 c2
    first | exact c22 | simpa using c22
  exact Nat.Coprime.mul_right (Nat.Coprime.pow_right k c4)
    (Nat.Coprime.mul_right (Nat.Coprime.pow_right k c2) (Nat.Coprime.pow_right k c3))

lemma arx32519_sn_n4_w16 (k : Nat) (hk : 3 ≤ k) : ¬ (S 4 k ∣ 4 ^ k * L 4 k) := by
  intro h
  have hc := arx32519_sn4_coprime_w16 k (by omega)
  have g := Nat.gcd_eq_left h
  have h1 : S 4 k = 1 := by
    rw [← g]
    first | exact hc | exact Nat.Coprime.gcd_eq_one hc
  have hpos : 0 < 2 ^ k * 3 ^ k := by positivity
  rw [arx32519_sn4_S_w16] at h1
  revert h1 hpos
  generalize 2 ^ k * 3 ^ k = a
  generalize 3 ^ k = b
  generalize 2 ^ k = c
  intro h1 hpos
  omega

lemma arx32519_n5c_fib1_w16 : fib 1 = 1 := rfl
lemma arx32519_n5c_fib2_w16 : fib 2 = 1 := rfl
lemma arx32519_n5c_fib3_w16 : fib 3 = 2 := rfl
lemma arx32519_n5c_fib4_w16 : fib 4 = 3 := rfl
lemma arx32519_n5c_fib5_w16 : fib 5 = 5 := rfl

lemma arx32519_n5c_L_w16 (k : Nat) : L 5 k = 2 ^ k * 3 ^ k * 5 ^ k := by
  have h : L 5 k = 1 * fib 1 ^ k * fib 2 ^ k * fib 3 ^ k * fib 4 ^ k * fib 5 ^ k := rfl
  rw [h]
  simp only [arx32519_n5c_fib1_w16, arx32519_n5c_fib2_w16, arx32519_n5c_fib3_w16,
    arx32519_n5c_fib4_w16, arx32519_n5c_fib5_w16, one_pow, Nat.one_mul]

lemma arx32519_n5c_range_w16 : List.range 5 = [0, 1, 2, 3, 4] := by
  first | rfl | decide | simp [List.range_succ]

lemma arx32519_n5c_closed_w16 (k : Nat) :
    S 5 k = 2 ^ k * 3 ^ k * 5 ^ k + 2 ^ k * 3 ^ k * 5 ^ k + 3 ^ k * 5 ^ k
      + 2 ^ k * 5 ^ k + 2 ^ k * 3 ^ k := by
  have h2 : 2 ^ k * 3 ^ k * 5 ^ k / 2 ^ k = 3 ^ k * 5 ^ k := by
    rw [Nat.mul_assoc]
    exact Nat.mul_div_cancel_left _ (pow_pos (by norm_num) k)
  have h3 : 2 ^ k * 3 ^ k * 5 ^ k / 3 ^ k = 2 ^ k * 5 ^ k := by
    have e : 2 ^ k * 3 ^ k * 5 ^ k = 3 ^ k * (2 ^ k * 5 ^ k) := by ring
    rw [e]
    exact Nat.mul_div_cancel_left _ (pow_pos (by norm_num) k)
  have h5 : 2 ^ k * 3 ^ k * 5 ^ k / 5 ^ k = 2 ^ k * 3 ^ k :=
    Nat.mul_div_cancel _ (pow_pos (by norm_num) k)
  unfold S
  rw [arx32519_n5c_range_w16]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.zero_add,
    Nat.reduceAdd, arx32519_n5c_fib1_w16, arx32519_n5c_fib2_w16, arx32519_n5c_fib3_w16,
    arx32519_n5c_fib4_w16, arx32519_n5c_fib5_w16, arx32519_n5c_L_w16, one_pow, Nat.div_one,
    Nat.add_zero, h2, h3, h5]
  ring

lemma arx32519_n5c_pow15_mod2_w16 (k : Nat) : (3 ^ k * 5 ^ k) % 2 = 1 := by
  rw [← Nat.mul_pow, Nat.pow_mod]
  norm_num

lemma arx32519_n5c_even_of_two_pow_w16 (k : Nat) (hk : 1 ≤ k) (m : Nat) : 2 ∣ 2 ^ k * m :=
  Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) m

lemma arx32519_n5c_not2_w16 (k : Nat) (hk : 1 ≤ k) : ¬ 2 ∣ S 5 k := by
  have e1 : 2 ∣ 2 ^ k * 3 ^ k * 5 ^ k := by
    rw [Nat.mul_assoc]
    exact arx32519_n5c_even_of_two_pow_w16 k hk _
  have e2 : 2 ∣ 2 ^ k * 5 ^ k := arx32519_n5c_even_of_two_pow_w16 k hk _
  have e3 : 2 ∣ 2 ^ k * 3 ^ k := arx32519_n5c_even_of_two_pow_w16 k hk _
  have o : (3 ^ k * 5 ^ k) % 2 = 1 := arx32519_n5c_pow15_mod2_w16 k
  rw [arx32519_n5c_closed_w16]
  revert e1 e2 e3 o
  generalize 2 ^ k * 3 ^ k * 5 ^ k = a
  generalize 3 ^ k * 5 ^ k = b
  generalize 2 ^ k * 5 ^ k = c
  generalize 2 ^ k * 3 ^ k = d
  intro e1 e2 e3 o h
  omega

lemma arx32519_n5c_not3_w16 (k : Nat) (hk : 1 ≤ k) : ¬ 3 ∣ S 5 k := by
  have e1 : 3 ∣ 2 ^ k * 3 ^ k * 5 ^ k := by
    have e : 2 ^ k * 3 ^ k * 5 ^ k = 3 ^ k * (2 ^ k * 5 ^ k) := by ring
    rw [e]
    exact Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) _
  have e2 : 3 ∣ 3 ^ k * 5 ^ k := Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) _
  have e3 : 3 ∣ 2 ^ k * 3 ^ k := Dvd.dvd.mul_left (dvd_pow_self 3 (by omega)) _
  have o : (2 ^ k * 5 ^ k) % 3 = 1 := by
    rw [← Nat.mul_pow, Nat.pow_mod]
    norm_num
  rw [arx32519_n5c_closed_w16]
  revert e1 e2 e3 o
  generalize 2 ^ k * 3 ^ k * 5 ^ k = a
  generalize 3 ^ k * 5 ^ k = b
  generalize 2 ^ k * 5 ^ k = c
  generalize 2 ^ k * 3 ^ k = d
  intro e1 e2 e3 o h
  omega

lemma arx32519_n5c_not5_w16 (k : Nat) (hk : 1 ≤ k) : ¬ 5 ∣ S 5 k := by
  have e1 : 5 ∣ 2 ^ k * 3 ^ k * 5 ^ k := Dvd.dvd.mul_left (dvd_pow_self 5 (by omega)) _
  have e2 : 5 ∣ 3 ^ k * 5 ^ k := Dvd.dvd.mul_left (dvd_pow_self 5 (by omega)) _
  have e3 : 5 ∣ 2 ^ k * 5 ^ k := Dvd.dvd.mul_left (dvd_pow_self 5 (by omega)) _
  have o : (2 ^ k * 3 ^ k) % 5 = 1 := by
    rw [← Nat.mul_pow, Nat.pow_mod]
    norm_num
  rw [arx32519_n5c_closed_w16]
  revert e1 e2 e3 o
  generalize 2 ^ k * 3 ^ k * 5 ^ k = a
  generalize 3 ^ k * 5 ^ k = b
  generalize 2 ^ k * 5 ^ k = c
  generalize 2 ^ k * 3 ^ k = d
  intro e1 e2 e3 o h
  omega

lemma arx32519_n5c_coprime_w16 (k : Nat) (hk : 1 ≤ k) :
    Nat.Coprime (S 5 k) (5 ^ k * L 5 k) := by
  rw [arx32519_n5c_L_w16]
  have p5 : Nat.Prime 5 := by norm_num
  have c2 : Nat.Coprime (S 5 k) 2 :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (arx32519_n5c_not2_w16 k hk))
  have c3 : Nat.Coprime (S 5 k) 3 :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr
      (arx32519_n5c_not3_w16 k hk))
  have c5 : Nat.Coprime (S 5 k) 5 :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd p5).mpr (arx32519_n5c_not5_w16 k hk))
  exact Nat.Coprime.mul_right (Nat.Coprime.pow_right k c5)
    (Nat.Coprime.mul_right
      (Nat.Coprime.mul_right (Nat.Coprime.pow_right k c2) (Nat.Coprime.pow_right k c3))
      (Nat.Coprime.pow_right k c5))

lemma arx32519_n5c_not_dvd_w16 (k : Nat) (hk : 3 ≤ k) : ¬ (S 5 k ∣ 5 ^ k * L 5 k) := by
  intro h
  have hc := arx32519_n5c_coprime_w16 k (by omega)
  have g := Nat.gcd_eq_left h
  have h1 : S 5 k = 1 := by
    rw [← g]
    first | exact hc | exact Nat.Coprime.gcd_eq_one hc
  have hpos : 0 < 2 ^ k * 3 ^ k * 5 ^ k := by positivity
  rw [arx32519_n5c_closed_w16] at h1
  revert h1 hpos
  generalize 2 ^ k * 3 ^ k * 5 ^ k = a
  generalize 3 ^ k * 5 ^ k = b
  generalize 2 ^ k * 5 ^ k = c
  generalize 2 ^ k * 3 ^ k = d
  intro h1 hpos
  omega

end OMA.S_arxiv_2611_32519

open OMA.S_arxiv_2611_32519

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_32519.main := by
  intro k hk n hn
  constructor
  · intro h
    by_contra hne
    rcases (show n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n by omega) with h3 | h4 | h5 | h6
    · subst h3
      exact arx32519_sn_n3_w16 k hk h
    · subst h4
      exact arx32519_sn_n4_w16 k hk h
    · subst h5
      exact arx32519_n5c_not_dvd_w16 k hk h
    · exact OMA.S_arxiv_2611_32519.arx32519_bn_big k n hk h6 h
  · intro hn12
    exact arx32519_if_direction_w16 k (by omega) n hn12
end _Lib_w16_2_oma_solution_assembly
