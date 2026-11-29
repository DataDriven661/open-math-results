/-!
Source: Wenwen Li, Jaroslav Nešetřil, Daqing Yang, "Generalized oriented chromatic numbers and
directed generalized coloring numbers of graphs", arXiv:2611.33681v1, Section 3, Problem 3.6.

Definitions (verbatim from the paper, Section 3). Fix a graph G, an ordering σ of V and an
orientation G⃗. x is weakly (k,+)-reachable from y if x ≤σ y and there is a directed path from y to x
with at most k arcs all of whose vertices z satisfy x ≤σ z; if moreover every internal vertex z
satisfies y <σ z, x is (k,+)-(strongly) reachable from y. S^{k,+}(y), W^{k,+}(y) are these sets
(both contain y); S^{k,-}, W^{k,-} are the same for the reversed orientation.
  col⁺_k(G⃗)  = min_σ max_y |S^{k,+}(y)|,          wcol⁺_k(G⃗) = min_σ max_y |W^{k,+}(y)|,
  col_k(G⃗)   = min_σ max_y |S^{k,+}(y) ∪ S^{k,-}(y)|, wcol_k(G⃗) = min_σ max_y |W^{k,+}(y) ∪ W^{k,-}(y)|,
  col_k(G) = max_{G⃗} col_k(G⃗),  wcol_k(G) = max_{G⃗} wcol_k(G⃗).
Problem 3.6: for any graph G and any k ≥ 1, is there an orientation G⃗ of G with
  col⁺_k(G⃗) = ⌈col_k(G)/2⌉ and wcol⁺_k(G⃗) = ⌈wcol_k(G)/2⌉ ?

Encoding. Graphs on Fin n as a symmetric irreflexive Bool adjacency; an orientation chooses
exactly one direction per edge; an ordering σ is an injective `pos : Fin n → Fin n` (position).
Walks replace paths: a shortest admissible walk is a path with the same vertex constraints, so the
reachable sets coincide. Reachability within ≤ k arcs is computed by k rounds of one-arc expansion
inside the allowed vertex set. `⌈m/2⌉ = (m+1)/2` on Nat. Values of min/max are characterised
exactly by "≤ c" predicates (an ordering achieving ≤ c exists / every orientation achieves ≤ c).

`main` states that the answer to Problem 3.6 is NO.
-/

namespace OMA.S_arxiv_2611_33681

/-- Number of `i : Fin n` with `p i`. -/
def cnt {n : Nat} (p : Fin n → Bool) : Nat :=
  Fin.foldl n (fun acc i => if p i then acc + 1 else acc) 0

/-- Some `u` with `R u` has an arc `u → v`. -/
def hitBy {n : Nat} (arc : Fin n → Fin n → Bool) (R : Fin n → Bool) (v : Fin n) : Bool :=
  Fin.foldl n (fun acc u => acc || (R u && arc u v)) false

/-- One round of expansion along arcs into allowed vertices. -/
def step {n : Nat} (arc : Fin n → Fin n → Bool) (allowed : Fin n → Bool) (R : Fin n → Bool) :
    Fin n → Bool :=
  fun v => R v || (allowed v && hitBy arc R v)

/-- `m` rounds of expansion. -/
def expand {n : Nat} (arc : Fin n → Fin n → Bool) (allowed : Fin n → Bool) :
    Nat → (Fin n → Bool) → (Fin n → Bool)
  | 0, R => R
  | m + 1, R => expand arc allowed m (step arc allowed R)

/-- Membership in the weakly (k,+)-reachable set W^{k,+}(y) w.r.t. arcs `arc` and positions `pos`:
`pos x ≤ pos y` and `x` is reached from `y` within `k` arcs through vertices `z` with
`pos x ≤ pos z`. -/
def W {n : Nat} (arc : Fin n → Fin n → Bool) (pos : Fin n → Fin n) (k : Nat) (y x : Fin n) : Bool :=
  decide (pos x ≤ pos y) &&
    expand arc (fun z => decide (pos x ≤ pos z)) k (fun z => decide (z = y)) x

/-- Membership in the (strongly) (k,+)-reachable set S^{k,+}(y) (for `k ≥ 1`): `x = y`, or
`pos x < pos y` and `x` is reached from `y` by at most `k` arcs whose internal vertices `z` all
satisfy `pos y < pos z`. -/
def S {n : Nat} (arc : Fin n → Fin n → Bool) (pos : Fin n → Fin n) (k : Nat) (y x : Fin n) : Bool :=
  decide (x = y) ||
    (decide (pos x < pos y) &&
      hitBy arc (expand arc (fun z => decide (pos y < pos z)) (k - 1) (fun z => decide (z = y))) x)

/-- Reversed orientation. -/
def rev {n : Nat} (arc : Fin n → Fin n → Bool) : Fin n → Fin n → Bool := fun u v => arc v u

/-- `max_y |set y|`. -/
def maxCard {n : Nat} (set : Fin n → Fin n → Bool) : Nat :=
  Fin.foldl n (fun m y => max m (cnt (set y))) 0

/-- The four rank-like quantities for a fixed orientation and ordering:
0 = |S⁺|, 1 = |W⁺|, 2 = |S⁺ ∪ S⁻|, 3 = |W⁺ ∪ W⁻| (each maximised over y). -/
def quantity {n : Nat} (which : Fin 4) (arc : Fin n → Fin n → Bool) (pos : Fin n → Fin n)
    (k : Nat) : Nat :=
  match which with
  | 0 => maxCard (fun y x => S arc pos k y x)
  | 1 => maxCard (fun y x => W arc pos k y x)
  | 2 => maxCard (fun y x => S arc pos k y x || S (rev arc) pos k y x)
  | 3 => maxCard (fun y x => W arc pos k y x || W (rev arc) pos k y x)

/-- `min_σ quantity ≤ c`. -/
def AtMost {n : Nat} (which : Fin 4) (arc : Fin n → Fin n → Bool) (k c : Nat) : Prop :=
  ∃ pos : Fin n → Fin n, (∀ a b, pos a = pos b → a = b) ∧ quantity which arc pos k ≤ c

/-- `min_σ quantity = c` for the orientation `arc`. -/
def HasValue {n : Nat} (which : Fin 4) (arc : Fin n → Fin n → Bool) (k c : Nat) : Prop :=
  AtMost which arc k c ∧ ∀ c', c' < c → ¬ AtMost which arc k c'

/-- A simple graph on `Fin n` (Bool adjacency, symmetric, irreflexive). -/
def IsSimple {n : Nat} (adj : Fin n → Fin n → Bool) : Prop :=
  (∀ u v, adj u v = adj v u) ∧ ∀ u, adj u u = false

/-- `arc` is an orientation of `adj`: arcs only along edges, exactly one direction per edge. -/
def IsOrientation {n : Nat} (adj arc : Fin n → Fin n → Bool) : Prop :=
  ∀ u v, (arc u v = true → adj u v = true) ∧ (adj u v = true → (arc u v = true ↔ arc v u = false))

/-- `max_{G⃗} min_σ quantity = c` (graph parameter col_k(G) for `which = 2`, wcol_k(G) for `3`). -/
def GraphValue {n : Nat} (which : Fin 4) (adj : Fin n → Fin n → Bool) (k c : Nat) : Prop :=
  (∀ arc, IsOrientation adj arc → AtMost which arc k c) ∧
    ∃ arc, IsOrientation adj arc ∧ HasValue which arc k c

/-- Problem 3.6 of Li–Nešetřil–Yang (arXiv:2611.33681) has a negative answer: there is a graph
`G` and `k ≥ 1` such that no orientation `G⃗` has both `col⁺_k(G⃗) = ⌈col_k(G)/2⌉` and
`wcol⁺_k(G⃗) = ⌈wcol_k(G)/2⌉`. -/
theorem main : ¬ ∀ (n : Nat) (adj : Fin n → Fin n → Bool), IsSimple adj →
    ∀ k, 1 ≤ k → ∀ c w, GraphValue 2 adj k c → GraphValue 3 adj k w →
      ∃ arc, IsOrientation adj arc ∧ HasValue 0 arc k ((c + 1) / 2) ∧ HasValue 1 arc k ((w + 1) / 2) := by
  sorry

end OMA.S_arxiv_2611_33681
