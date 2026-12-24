import Std

/-! Deterministic parts of the random release argument. Costs are
strict ranks. A trace records sets, without the order within a set. -/
namespace LinearMatroid.Release
variable {α : Type}

/-- After the checkpoint the distinguished labels are available forever.
A dearer label cannot have a later final exit than a cheaper one.
Single exits make the order strict. -/
theorem exitOrder (selected : Nat → α → Prop) (w last : α → Nat)
    (x y : α) (hx : selected (last x) x)
    (finished : ∀ t, selected t y → t ≤ last y)
    (downward : ∀ t, selected t x → w y < w x → selected t y)
    (single : last x = last y → x = y)
    (dearer : w y < w x) : last x < last y := by
  have h := finished _ (downward _ hx dearer)
  exact Nat.lt_of_le_of_ne h (fun eq => (Nat.ne_of_lt dearer) (congrArg w (single eq).symm))

/-- Of h open slots, cheap labels get priority, then ordinary
labels, then fillers. -/
def middle (h cheap avail : Nat) := min (h-cheap) avail

theorem shortage (h cheap avail k : Nat)
    (deficit : cheap+k ≤ h) (enough : k ≤ avail) :
    k ≤ middle h cheap avail :=
  Nat.le_min.mpr ⟨by omega,enough⟩

/-- For a fixed starting basis with j cheap pairs represented,
eight times the mean available counts are 4m-j and 3m+j.
On the event of small fluctuations, at least m/64 are in the middle. -/
theorem checkpoint (m j h cheap avail : Nat) (overlap : m ≤ 4*j)
    (slots : 64*m ≤ 128*h+m)
    (low : 128*cheap + 16*j ≤ 65*m)
    (mid : 48*m + 16*j ≤ 128*avail + m) :
    m ≤ 64 * middle h cheap avail := by
  unfold middle
  omega

/-- In a uniform release, k places are open and l cheap labels
have arrived. Only the boundary band on one side can differ. -/
theorem band (k l b : Nat) (left : l ≤ k+b) (right : k ≤ l+b) :
    (l-k) + (k-l) ≤ b := by omega

end LinearMatroid.Release
