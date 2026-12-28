import LinearMatroid.SlotBarrier

/-! The mandatory cycle and rank-split obstruction in THIRD_CYCLE.md. -/
namespace LinearMatroid.ThirdCycle
open SlotBarrier
abbrev Idx := Fin 6
def A (i j : Idx) := (#[56,48,14,37,5,10][i.val]!).testBit j.val
def B (j i : Idx) := (#[52,35,36,3,26,24][j.val]!).testBit i.val
def dot (i j : Idx) := ((List.finRange 6).map fun h =>
  if A i h && B h j then 1 else 0).sum % 2

theorem inverse : ∀ i j, dot i j = if i = j then 1 else 0 := by decide

def px (i : Idx) := #[0,1,3,4,6,9][i.val]!
def py (j : Idx) := #[7,10,8,11,2,5][j.val]!
def qx (i : Idx) := #[6,8,3,10,11,4][i.val]!
def qy (j : Idx) := #[0,1,2,5,7,9][j.val]!
def rx (i : Idx) := #[0,1,2,2,2,2][i.val]!
def ry (j : Idx) := #[2,2,2,0,1,2][j.val]!
def cx (i : Idx) := #[0,0,1,1,1,0][i.val]!
def cy (j : Idx) := #[1,0,1,0,0,1][j.val]!

/-- The colours can coarsen the actual components. The second test
allows the additional block used in the higher-dimensional family. -/
theorem orders : ∀ i j,
    (A i j = true → px i < py j ∧ (qy j < qx i → rx i = ry j)) ∧
    (B j i = true ∨ (j = 0 ∧ i = 3) →
      qy j < qx i ∧ (px i < py j → cx i = cy j)) := by decide

def partner (i : Idx) : Idx := #[3,4,2,5,0,1][i.val]!
theorem shared : ∀ i, (∀ j, partner i = partner j → i = j) ∧
    A i (partner i) = true ∧ B (partner i) i = true := by decide

theorem impossible (pX pY qX qY : Idx → Nat)
    (first : ∀ i j, A i j = true → pX i < pY j)
    (second : ∀ j i, B j i = true → qY j < qX i)
    (across : ∀ i j, A i j = true → rx i ≠ ry j →
      qX i < pY j ∧ pX i < qY j)
    (back : ∀ j i, B j i = true → cy j ≠ cx i → pY j < pX i) : False := by
  have := second 3 0 (by decide)
  have := (across 0 4 (by decide) (by decide)).1
  have := back 4 3 (by decide) (by decide)
  have := first 3 0 (by decide)
  have := back 0 5 (by decide) (by decide)
  have := (across 5 3 (by decide) (by decide)).2
  omega

/-- The extra y0 coordinates are the only part of the perturbed
support with a projection onto x4. -/
theorem projection : A 4 0 = true ∧ B 0 3 = false ∧
    ∀ j, B j 3 = true → A 4 j = false := by decide

/-- Index the groups along the reverse of a directed Hamiltonian cycle. -/
abbrev Group := Fin 12
def cycle (i j : Group) : Prop := j = i+1
def group (i : Group) : Group := #[0,7,5,8,2,6,4,11,3,10,1,9][i.val]!
def arc (u v : Group) : Bool :=
  if u.val < 6 then v.val ≥ 6 && A (Fin.ofNat 6 u.val) (Fin.ofNat 6 v.val)
  else v.val < 6 && B (Fin.ofNat 6 u.val) (Fin.ofNat 6 v.val)

theorem tour : (∀ i j, group i = group j → i = j) ∧
    ∀ i, arc (group (i+1)) (group i) = true := by decide

def advance (i : Group) : Nat → Group
  | 0 => i
  | k+1 => advance i k + 1

theorem paths (i j : Group) : Walk cycle i j := by
  have step (k : Nat) : Walk cycle i (advance i k) := by
    induction k with
    | zero => exact Walk.nil _
    | succ k ih => exact Walk.step ih rfl
  have eq : ∀ a b : Group, advance a (b-a).val = b := by decide
  simpa only [eq i j] using step (j-i).val

theorem largeLeaf {m p : Nat} {ok : (Group → Nat) → Prop}
    (tr : Tree cycle (fun _ => m) p ok) (cheap : 2*p < m) :
    ∃ t, ok t ∧ ∀ i, m < 2*t i := by
  have incoming : ∀ j : Group, ∃ i, cycle i j := by
    intro j
    exact ⟨j-1,(by exact (show ∀ i : Group, i = i-1+1 by decide) j)⟩
  obtain ⟨t,h,sz⟩ := large paths incoming tr (fun _ => cheap)
  exact ⟨t,h,fun i => by have := sz i; omega⟩

/-- If each next label has its incoming support already present,
a topological scan cannot increase the rank of the starting set. -/
def pool {α : Type} (S : Mask α) (xs : List α) : Mask α := fun i => S i ∨ i ∈ xs

theorem sweep {α : Type} (M : Rank α) (S : Mask α) (xs : List α)
    (incoming : α → Mask α)
    (spans : ∀ i ∈ xs, M.r (add i (incoming i)) = M.r (incoming i))
    (ordered : ∀ i t, (∃ l, xs = l ++ i::t) → Sub (incoming i) (pool S t)) :
    M.r (pool S xs) = M.r S := by
  induction xs with
  | nil => rw [show pool S [] = S by funext i; simp [pool]]
  | cons i xs ih =>
    have eq := ih (fun j h => spans j (by simp [h])) (by
      rintro j t ⟨l,rfl⟩
      exact ordered j t ⟨i::l,rfl⟩)
    have := M.diminish i _ _ (ordered i xs ⟨[],rfl⟩)
    have := M.step i (pool S xs)
    have := spans i (by simp)
    rw [show pool S (i::xs) = add i (pool S xs) by
      funext j; simp [pool,add,or_left_comm]]
    omega

theorem hallLoss (d targets paid seeds : Nat)
    (complement : seeds + targets = 2*d + paid) (spanning : d ≤ seeds) :
    targets ≤ d + paid := by omega

end LinearMatroid.ThirdCycle
