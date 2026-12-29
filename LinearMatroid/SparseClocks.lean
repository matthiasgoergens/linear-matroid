import LinearMatroid.CellClosing
import LinearMatroid.ChainTiers

namespace LinearMatroid.SparseClocks

/-- Every row arriving by closure fits the closing price. Every
crossing target arrives at or after closure, even with ties. -/
theorem crossing (price : Nat → Nat) (x y i j t : Nat)
    (mono : ∀ u v, u ≤ v → price u ≤ price v)
    (row : x ≤ price i) (arrived : i ≤ j)
    (target : price t < y) (late : j ≤ t) :
    x ≤ price j ∧ price j < y :=
  ⟨Nat.le_trans row (mono _ _ arrived), Nat.lt_of_le_of_lt (mono _ _ late) target⟩

/-- A trigger has a fresh neighbour whose fundamental support contains
no later trigger. Closure of the complement thus contains all triggers. -/
theorem avoid {α : Type} (T spanned : α → Prop) (date : α → Nat)
    (base : ∀ x, ¬ T x → spanned x)
    (circuit : ∀ x, T x → (∀ y, T y → date y < date x → spanned y) → spanned x) :
    ∀ x, spanned x := by
  suffices ∀ d x, date x < d → spanned x by
    exact fun x => this (date x + 1) x (by omega)
  intro d
  induction d with
  | zero => intro x h; omega
  | succ d ih =>
    intro x h
    by_cases t : T x
    · exact circuit x t fun y _ lt => ih y (by omega)
    · exact base x t

/-- Enumerating one index per trigger costs at most one bit per
input label in total. -/
theorem indices (sizes : List Nat) (a n : Nat) (large : ∀ m ∈ sizes, a < m)
    (volume : sizes.sum ≤ n) : sizes.length * a ≤ n :=
  CellClosing.dates sizes a n large volume

/-- Depth-independent population accounting. Two price phases together
spend at most 32 bits per local label. Units are scaled by the local
solver rate. -/
theorem squareVolume (n v loss h : Rat) (start : 0 ≤ n) (mass : 0 ≤ h)
    (cost : 4096*loss ≤ h + 32*v)
    (repair : 2*v ≤ 2*n + v + 36*loss) :
    v ≤ 3*n + h := by grind

/-- Guessing in one polarity, with at most z missing rows and z
incorrect reports, under the local stopping condition. -/
theorem hit (rows q z e c : Rat) (seen : rows ≤ q+z)
    (wrong : e ≤ z) (clean : q ≤ 13*c + 48*e) :
    rows ≤ 13*c + 49*z := by grind

end LinearMatroid.SparseClocks
