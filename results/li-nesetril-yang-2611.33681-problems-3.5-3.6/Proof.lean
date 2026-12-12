import Mathlib.Tactic
import OMAStatements.S_arxiv_2611_33681

namespace P4K2

open OMA.S_arxiv_2611_33681

def adj : Fin 4 → Fin 4 → Bool := fun u v => (u.val + 1 == v.val) || (v.val + 1 == u.val)

theorem foldl4 {α : Type} (f : α → Fin 4 → α) (x : α) :
    Fin.foldl 4 f x = f (f (f (f x 0) 1) 2) 3 := by
  first
    | ((rw [Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_zero]) <;> rfl)
    | ((simp only [Fin.foldl_succ_last, Fin.foldl_zero]) <;> rfl)
    | rfl

def hitByM (arc : Fin 4 → Fin 4 → Bool) (R : Fin 4 → Bool) (v : Fin 4) : Bool :=
  (((false || (R 0 && arc 0 v)) || (R 1 && arc 1 v)) || (R 2 && arc 2 v)) || (R 3 && arc 3 v)

theorem hitBy_eq (arc : Fin 4 → Fin 4 → Bool) (R : Fin 4 → Bool) (v : Fin 4) :
    hitBy arc R v = hitByM arc R v := by
  unfold hitBy
  (rw [foldl4]) <;> rfl

def stepM (arc : Fin 4 → Fin 4 → Bool) (allowed : Fin 4 → Bool) (R : Fin 4 → Bool) :
    Fin 4 → Bool :=
  fun v => R v || (allowed v && hitByM arc R v)

noncomputable def expandM (arc : Fin 4 → Fin 4 → Bool) (allowed : Fin 4 → Bool) :
    Nat → (Fin 4 → Bool) → (Fin 4 → Bool)
  | 0, R => R
  | m + 1, R => expandM arc allowed m (stepM arc allowed R)

theorem expand_eq (arc : Fin 4 → Fin 4 → Bool) (allowed : Fin 4 → Bool) :
    ∀ (m : Nat) (R : Fin 4 → Bool), expand arc allowed m R = expandM arc allowed m R
  | 0, _ => rfl
  | m + 1, R => by
    have hs : step arc allowed R = stepM arc allowed R := by
      funext v
      show (R v || (allowed v && hitBy arc R v)) = (R v || (allowed v && hitByM arc R v))
      rw [hitBy_eq]
    show expand arc allowed m (step arc allowed R) = expandM arc allowed m (stepM arc allowed R)
    rw [hs]
    exact expand_eq arc allowed m _

noncomputable def WM (arc : Fin 4 → Fin 4 → Bool) (pos : Fin 4 → Fin 4) (k : Nat) (y x : Fin 4) : Bool :=
  decide (pos x ≤ pos y) &&
    expandM arc (fun z => decide (pos x ≤ pos z)) k (fun z => decide (z = y)) x

theorem W_eq (arc : Fin 4 → Fin 4 → Bool) (pos : Fin 4 → Fin 4) (k : Nat) (y x : Fin 4) :
    W arc pos k y x = WM arc pos k y x := by
  unfold W WM
  rw [expand_eq]

noncomputable def SM (arc : Fin 4 → Fin 4 → Bool) (pos : Fin 4 → Fin 4) (k : Nat) (y x : Fin 4) : Bool :=
  decide (x = y) ||
    (decide (pos x < pos y) &&
      hitByM arc (expandM arc (fun z => decide (pos y < pos z)) (k - 1) (fun z => decide (z = y))) x)

theorem S_eq (arc : Fin 4 → Fin 4 → Bool) (pos : Fin 4 → Fin 4) (k : Nat) (y x : Fin 4) :
    S arc pos k y x = SM arc pos k y x := by
  unfold S SM
  rw [expand_eq, hitBy_eq]

def cntStep (p : Fin 4 → Bool) (acc : Nat) (i : Fin 4) : Nat := if p i then acc + 1 else acc

def cntM (p : Fin 4 → Bool) : Nat :=
  cntStep p (cntStep p (cntStep p (cntStep p 0 0) 1) 2) 3

theorem cnt_eq (p : Fin 4 → Bool) : cnt p = cntM p := by
  unfold cnt
  (rw [foldl4]) <;> rfl

def maxCardM (set : Fin 4 → Fin 4 → Bool) : Nat :=
  max (max (max (max 0 (cntM (set 0))) (cntM (set 1))) (cntM (set 2))) (cntM (set 3))

theorem maxCard_eq (set : Fin 4 → Fin 4 → Bool) : maxCard set = maxCardM set := by
  unfold maxCard maxCardM
  rw [foldl4]
  (simp only [cnt_eq]) <;> rfl

theorem q1 (arc : Fin 4 → Fin 4 → Bool) (pos : Fin 4 → Fin 4) (k : Nat) :
    quantity 1 arc pos k = maxCardM (fun y x => WM arc pos k y x) := by
  show maxCard (fun y x => W arc pos k y x) = _
  rw [maxCard_eq]
  (simp only [W_eq]) <;> rfl

theorem q2 (arc : Fin 4 → Fin 4 → Bool) (pos : Fin 4 → Fin 4) (k : Nat) :
    quantity 2 arc pos k =
      maxCardM (fun y x => SM arc pos k y x || SM (rev arc) pos k y x) := by
  show maxCard (fun y x => S arc pos k y x || S (rev arc) pos k y x) = _
  rw [maxCard_eq]
  (simp only [S_eq]) <;> rfl

theorem q3 (arc : Fin 4 → Fin 4 → Bool) (pos : Fin 4 → Fin 4) (k : Nat) :
    quantity 3 arc pos k =
      maxCardM (fun y x => WM arc pos k y x || WM (rev arc) pos k y x) := by
  show maxCard (fun y x => W arc pos k y x || W (rev arc) pos k y x) = _
  rw [maxCard_eq]
  (simp only [W_eq]) <;> rfl

def mk (b0 b1 b2 : Bool) (u v : Fin 4) : Bool :=
  match u.val, v.val with
  | 0, 1 => b0
  | 1, 0 => !b0
  | 1, 2 => b1
  | 2, 1 => !b1
  | 2, 3 => b2
  | 3, 2 => !b2
  | _, _ => false

def pv (a b c d : Fin 4) (i : Fin 4) : Fin 4 :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

theorem pos_eta (pos : Fin 4 → Fin 4) : pos = pv (pos 0) (pos 1) (pos 2) (pos 3) := by
  funext i
  fin_cases i <;> rfl

theorem hsimple : IsSimple adj := by
  unfold IsSimple
  decide

theorem orient_eq (arc : Fin 4 → Fin 4 → Bool) (h : IsOrientation adj arc) :
    arc = mk (arc 0 1) (arc 1 2) (arc 2 3) := by
  unfold IsOrientation at h
  have off : ∀ u v, adj u v = false → arc u v = false := by
    intro u v huv
    cases hc : arc u v
    · rfl
    · have h2 := (h u v).1 hc
      rw [huv] at h2
      exact absurd h2 (by decide)
  have rv : ∀ u v, adj u v = true → arc v u = !arc u v := by
    intro u v huv
    have key := (h u v).2 huv
    revert key
    cases arc u v <;> cases arc v u <;> decide
  funext u v
  fin_cases u <;> fin_cases v <;>
    first
      | rfl
      | exact (off _ _ (by decide)).trans rfl
      | exact (rv _ _ (by decide)).trans rfl

theorem orient_T : IsOrientation adj (mk true true true) := by
  unfold IsOrientation
  decide

theorem ubM2 : ∀ b0 b1 b2 : Bool,
    maxCardM (fun y x => SM (mk b0 b1 b2) (pv 2 0 1 3) 2 y x ||
      SM (rev (mk b0 b1 b2)) (pv 2 0 1 3) 2 y x) ≤ 2 := by
  decide +kernel

theorem ubM3 : ∀ b0 b1 b2 : Bool,
    maxCardM (fun y x => WM (mk b0 b1 b2) (pv 2 0 1 3) 2 y x ||
      WM (rev (mk b0 b1 b2)) (pv 2 0 1 3) 2 y x) ≤ 3 := by
  decide +kernel

theorem lbM2 : ∀ a b c d : Fin 4, (∀ x y : Fin 4, pv a b c d x = pv a b c d y → x = y) →
    2 ≤ maxCardM (fun y x => SM (mk true true true) (pv a b c d) 2 y x ||
      SM (rev (mk true true true)) (pv a b c d) 2 y x) := by
  decide +kernel

theorem lbM3 : ∀ a b c d : Fin 4, (∀ x y : Fin 4, pv a b c d x = pv a b c d y → x = y) →
    3 ≤ maxCardM (fun y x => WM (mk true true true) (pv a b c d) 2 y x ||
      WM (rev (mk true true true)) (pv a b c d) 2 y x) := by
  decide +kernel

theorem plusM : ∀ b0 b1 b2 : Bool, ∃ a b c d : Fin 4,
    (∀ x y : Fin 4, pv a b c d x = pv a b c d y → x = y) ∧
      maxCardM (fun y x => WM (mk b0 b1 b2) (pv a b c d) 2 y x) ≤ 1 := by
  decide +kernel

theorem inj_A : ∀ x y : Fin 4, pv 2 0 1 3 x = pv 2 0 1 3 y → x = y := by
  decide +kernel

theorem ub2 (b0 b1 b2 : Bool) : AtMost 2 (mk b0 b1 b2) 2 2 := by
  unfold AtMost
  refine ⟨pv 2 0 1 3, inj_A, ?_⟩
  rw [q2]
  exact ubM2 b0 b1 b2

theorem ub3 (b0 b1 b2 : Bool) : AtMost 3 (mk b0 b1 b2) 2 3 := by
  unfold AtMost
  refine ⟨pv 2 0 1 3, inj_A, ?_⟩
  rw [q3]
  exact ubM3 b0 b1 b2

theorem lb2 (pos : Fin 4 → Fin 4) (hinj : ∀ a b, pos a = pos b → a = b) :
    2 ≤ quantity 2 (mk true true true) pos 2 := by
  have e := pos_eta pos
  rw [q2, e]
  rw [e] at hinj
  exact lbM2 _ _ _ _ hinj

theorem lb3 (pos : Fin 4 → Fin 4) (hinj : ∀ a b, pos a = pos b → a = b) :
    3 ≤ quantity 3 (mk true true true) pos 2 := by
  have e := pos_eta pos
  rw [q3, e]
  rw [e] at hinj
  exact lbM3 _ _ _ _ hinj

theorem hcol : GraphValue 2 adj 2 2 := by
  unfold GraphValue
  refine ⟨fun arc h => ?_, mk true true true, orient_T, ?_⟩
  · rw [orient_eq arc h]
    exact ub2 _ _ _
  · unfold HasValue
    refine ⟨ub2 true true true, ?_⟩
    intro c' hc' hat
    unfold AtMost at hat
    obtain ⟨pos, hinj, hq⟩ := hat
    have h1 := lb2 pos hinj
    omega

theorem hwcol : GraphValue 3 adj 2 3 := by
  unfold GraphValue
  refine ⟨fun arc h => ?_, mk true true true, orient_T, ?_⟩
  · rw [orient_eq arc h]
    exact ub3 _ _ _
  · unfold HasValue
    refine ⟨ub3 true true true, ?_⟩
    intro c' hc' hat
    unfold AtMost at hat
    obtain ⟨pos, hinj, hq⟩ := hat
    have h1 := lb3 pos hinj
    omega

theorem hplus (arc : Fin 4 → Fin 4 → Bool) (h : IsOrientation adj arc) : AtMost 1 arc 2 1 := by
  rw [orient_eq arc h]
  obtain ⟨a, b, c, d, hi, hq⟩ := plusM (arc 0 1) (arc 1 2) (arc 2 3)
  unfold AtMost
  refine ⟨pv a b c d, hi, ?_⟩
  rw [q1]
  exact hq

theorem not_hv (arc : Fin 4 → Fin 4 → Bool) (h : IsOrientation adj arc) :
    ¬ HasValue 1 arc 2 2 := by
  intro hv
  unfold HasValue at hv
  exact hv.2 1 (by decide) (hplus arc h)

end P4K2

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_33681.main := by
  intro h
  obtain ⟨arc, hor, -, hv⟩ := h 4 P4K2.adj P4K2.hsimple 2 (by decide) 2 3 P4K2.hcol P4K2.hwcol
  exact P4K2.not_hv arc hor hv
