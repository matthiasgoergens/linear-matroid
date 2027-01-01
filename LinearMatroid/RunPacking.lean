import Std

/-! Intersecting columns and rows private to distinct minor components.
Row positions keep their original numbers throughout the recursion. -/
namespace LinearMatroid.RunPacking

structure Segment where
  lo : Nat
  hi : Nat

def hits (s : Segment) (x : Nat) := s.lo ≤ x ∧ x ≤ s.hi

/-- A full column run is needed on the private sublist, otherwise
the latter admits a shorter cover by intervals of row positions. -/
theorem needed (runs : List Segment) (privateRow : Nat → Prop)
    (minimal : ∀ l : List Segment, (∀ x, privateRow x →
      ((∃ s ∈ runs, hits s x) ↔ (∃ s ∈ l, hits s x))) → runs.length ≤ l.length)
    (s : Segment) (mem : s ∈ runs) : ∃ x, privateRow x ∧ hits s x := by
  classical
  apply Classical.byContradiction
  intro no
  have shorter := minimal (runs.erase s) (by
    intro x px
    constructor
    · rintro ⟨t,mt,ht⟩
      have ne : t ≠ s := fun h => no ⟨x,px,h ▸ ht⟩
      exact ⟨t,(List.mem_erase_of_ne ne).mpr mt,ht⟩
    · rintro ⟨t,mt,ht⟩
      exact ⟨t,List.erase_subset mt,ht⟩)
  rw [List.length_erase_of_mem mem] at shorter
  have := List.length_pos_of_mem mem
  omega

/-- A run meeting a neighbour's interval must lie strictly to one
side of that neighbour's private row. On each side there is room
for just one neighbour, since the nearer private row blocks the other. -/
theorem clash {s t u : Segment} {a b x y : Nat}
    (sx : hits s x) (sy : hits s y) (tx : hits t x) (uy : hits u y)
    (ta : hits t a) (ub : hits u b)
    (sa : ¬hits s a) (sb : ¬hits s b)
    (side : (a < s.lo) ↔ (b < s.lo)) : hits t b ∨ hits u a := by
  unfold hits at *
  omega

/-- One representative per other component. Its chosen run meets
a central run at x and has a private row a. -/
theorem bound {n d : Nat} (center : Fin d → Segment)
    (which : Fin n → Fin d) (other : Fin n → Segment) (x a : Fin n → Nat)
    (contact : ∀ i, hits (center (which i)) (x i) ∧ hits (other i) (x i))
    (anchor : ∀ i, hits (other i) (a i) ∧ ¬hits (center (which i)) (a i))
    (avoid : ∀ i j, i ≠ j → ¬hits (other i) (a j)) :
    n ≤ 2*d := by
  let code (i : Fin n) := (which i, decide (a i < (center (which i)).lo))
  have inj : ∀ i j, i ≠ j → code i ≠ code j := by
    intro i j ne eq
    obtain ⟨e,h⟩ := Prod.mk.inj eq
    obtain ⟨si,ti⟩ := contact i
    obtain ⟨sj,tj⟩ := contact j
    obtain ⟨ai,bi⟩ := anchor i
    obtain ⟨aj,bj⟩ := anchor j
    rw [e] at si bi h
    have side : (a i < (center (which j)).lo) ↔ (a j < (center (which j)).lo) := by
      simpa using h
    exact (clash si sj ti tj ai aj bi bj side).elim (avoid i j ne) (avoid j i (Ne.symm ne))
  let slots := (List.finRange d).map (fun k => (k,true)) ++
               (List.finRange d).map (fun k => (k,false))
  have nd : ((List.finRange n).map code).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange n).imp (fun {i j} => inj i j))
  have sub : (List.finRange n).map code ⊆ slots := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    simp [slots,code]
    omega
  have := nd.length_le_of_subset sub
  simp [slots] at this
  omega

/-- A row violated on a circuit cannot contain an external nonloop
of the direct sum. Removing a circuit member decreases occupancy
by at most one, adding the nonloop restores the violation. -/
theorem privateQuota (cap occupied afterRemoval : Nat) (external : Bool)
    (violated : cap < occupied) (unit : occupied ≤ afterRemoval + 1)
    (independent : afterRemoval + external.toNat ≤ cap) :
    external = false := by
  cases external <;> simp_all <;> omega

/-- Abstract level induction. A presentation has a bound on every
column. Each child's private presentation inherits that bound, and
a column attaining it needs every run. The crowded case is ruled
out by the slot count above. -/
theorem levels {P : Type} (level : P → Nat → Prop) (width : P → Nat)
    (base : ∀ p, level p 0 → 1 ≤ width p)
    (split : ∀ p j, level p (j+1) →
      ∃ (n : Nat) (child : Fin (n+1) → P), 2*(j+1) < n ∧
        (∀ i, level (child i) j) ∧
        ((∀ i, width p ≤ width (child i)) → n ≤ 2*width p))
    (j : Nat) (p : P) (hp : level p j) : j+1 ≤ width p := by
  induction j generalizing p with
  | zero => exact base p hp
  | succ j ih =>
    obtain ⟨n,child,big,sub,slots⟩ := split p j hp
    apply Classical.byContradiction
    intro bad
    have := slots (fun i => Nat.le_trans (by omega : width p ≤ j+1)
      (ih (child i) (sub i)))
    omega

end LinearMatroid.RunPacking
