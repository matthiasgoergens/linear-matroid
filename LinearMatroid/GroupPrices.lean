import LinearMatroid.PriceRegions

/-! Aggregated price errors for the relaxation by group unions. -/
namespace LinearMatroid.GroupPrices
open Classical PriceRegions InversionMatch
noncomputable section
variable {α : Type}

def count (xs : List α) (A U : Mask α) := card xs (inside A U)

/-- A useful directed count error. For a partition, maximise over
all choices of a union to count the positive part of the residual. -/
def fits (xs : List α) (group : α → Nat) (A B : Mask α) (d : Nat) :=
  ∀ U : Mask α, (∀ x y, group x = group y → U x → U y) →
    count xs A U ≤ count xs B U + d

def grouped (group p : α → Nat) := ∀ x y, group x = group y → p x = p y

theorem compareCounts (M : Rank α) (xs : List α) (nd : xs.Nodup) (full : ∀ x, x ∈ xs)
    {p q : Order α} {a b : α → Nat} (pa : respects p a) (qb : respects q b)
    (w g : α → Nat) (ga : grouped g a) (gb : grouped g b) (s v : Nat)
    (over : fits xs g (classify w a) (win M p) s)
    (under : fits xs g (win M p) (classify w a) v)
    (hi : fits xs g (win M q) (classify w b) 0)
    (lo : fits xs g (classify w b) (win M q) 0) :
    card xs (err (classify w a) (classify w b)) ≤ s+v := by
  have ab (x y : α) (e : g x = g y) (h : region a b x) : region a b y := by
    unfold region at *
    rw [← ga x y e, ← gb x y e]
    exact h
  have ba (x y : α) (e : g x = g y) (h : region b a x) : region b a y := by
    unfold region at *
    rw [← ga x y e, ← gb x y e]
    exact h
  exact stability M xs nd full pa qb w s 0 0 v (over _ ab) (hi _ ab) (lo _ ba) (under _ ba)

theorem triangle (xs : List α) (A H G : Mask α) :
    card xs (err A G) ≤ card xs (err A H) + card xs (err H G) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [card,err] at *
    by_cases a : A x <;> by_cases h : H x <;> by_cases g : G x <;>
      simp [a,h,g] <;> omega

/-- If all arcs outside Z are respected, the cost can be changed
only on Z to make the original optimum price-greedy again. -/
def pin (p : α → Nat) (G Z : Mask α) (m : Nat) (x : α) :=
  if Z x then (if G x then 0 else m+1) else p x

theorem pinned (p : α → Nat) (G Z : Mask α) (m : Nat) (x y : α)
    (h : G x) (k : ¬ G y) (bound : p x ≤ m)
    (arc : ¬ Z x → ¬ Z y → p x ≤ p y) :
    pin p G Z m x ≤ pin p G Z m y := by
  unfold pin
  split <;> split <;> simp_all <;> omega

/-- A changed exceptional bit pays once across the two distances,
leaving one unit for a clean partner. -/
theorem exceptions (xs : List α) (G H X Z : Mask α)
    (clean : ∀ x, ¬ Z x → (H x ↔ G x))
    (pairs : card xs (inside (err G X) (fun x => ¬Z x)) ≤
      card xs (inside (err G X) Z)) :
    card xs (err G H) + card xs (err H X) ≤ 2 * card xs Z := by
  suffices card xs (err G H) + card xs (err H X) + card xs (inside (err G X) Z) ≤
      2 * card xs Z + card xs (inside (err G X) (fun x => ¬Z x)) by omega
  clear pairs
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have := clean x
    simp only [card,err,inside] at *
    by_cases a : G x <;> by_cases h : H x <;> by_cases b : X x <;>
      by_cases c : Z x <;> simp [a,h,b,c] at * <;> omega

end
end LinearMatroid.GroupPrices
