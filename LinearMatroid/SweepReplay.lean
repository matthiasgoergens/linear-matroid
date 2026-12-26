import Std

/-! Replay binary answers by marking switch times, without transmitting
the identity of the queried stream. See SWEEP_REPLAY.md. -/
namespace LinearMatroid.SweepReplay
variable {α : Type} [DecidableEq α]

/-- The stream ID can be a function of all earlier recovered replies. -/
def replay (next : List Bool → α) (history : List Bool) (on : List α) :
    List Bool → List Bool
  | [] => []
  | mark::rest =>
    let i := next history
    let b := mark || decide (i ∈ on)
    b :: replay next (b::history) (if b then i::on else on) rest

/-- A previously positive stream stays positive. -/
def Valid (next : List Bool → α) (history : List Bool) (on ids : List α) :
    List Bool → Prop
  | [] => True
  | b::rest =>
    let i := next history
    i ∈ ids ∧ (i ∈ on → b = true) ∧
      Valid next (b::history) (if b then i::on else on) ids rest

theorem switches (next : List Bool → α) (history : List Bool) (on ids : List α)
    (answers : List Bool) (h : Valid next history on ids answers) :
    ∃ marks, marks.length = answers.length ∧
      marks.count true ≤ (ids.filter fun i => decide (i ∉ on)).length ∧
      replay next history on marks = answers := by
  induction answers generalizing history on with
  | nil => exact ⟨[],rfl,by simp,rfl⟩
  | cons b rest ih =>
    simp only [Valid] at h
    obtain ⟨inside,yes,h⟩ := h
    obtain ⟨ms,len,c,r⟩ := ih _ _ h
    cases b with
    | false =>
      have no : next history ∉ on := fun p => Bool.noConfusion (yes p)
      exact ⟨false::ms,by simp [len],by simpa using c,by simp [replay,no]; exact r⟩
    | true =>
      simp only [ite_true] at c r
      have eq : (ids.filter fun i => decide (i ∉ next history :: on)) =
          (ids.filter fun i => decide (i ∉ on)).filter (fun i => decide (i ≠ next history)) := by
        rw [List.filter_filter]
        simp [not_or]
      rw [eq] at c
      by_cases p : next history ∈ on
      · exact ⟨false::ms,by simp [len],by simpa using Nat.le_trans c (List.length_filter_le _ _),
          by simp [replay,p,r]⟩
      refine ⟨true::ms,by simp [len],?_,by simp [replay,r]⟩
      rw [List.count_cons_self]
      apply Nat.succ_le_of_lt
      apply Nat.lt_of_le_of_lt c
      exact List.length_filter_lt_length_iff_exists.mpr ⟨next history,by simp [inside,p],by simp⟩
end LinearMatroid.SweepReplay
