import LinearMatroid.ArrivalVolume
import LinearMatroid.WinnerWindow

namespace LinearMatroid.WindowVolume
open Classical ArrivalVolume WinnerWindow
noncomputable section
variable {α : Type}

/-- In an interval, all cheaper labels outside it are contracted.
Giving these earlier arrival times can only suppress records. -/
theorem slice (M : Rank α) (cheap : α → Mask α) (x : α)
    (prior cell arrived : Mask α)
    (cut : ∀ y, cheap x y → prior y ∨ cell y)
    (localWin : record M cheap x (fun y => prior y ∨ (cell y ∧ arrived y))) :
    record M cheap x arrived := by
  apply Rank.smaller _ localWin
  intro y h
  have := cut y h.2
  exact ⟨this.imp_right (fun c => ⟨c,h.1⟩), h.2⟩

theorem charges (r s i : Nat) (hs : s ≤ r) (hi : i < r)
    (events : Nat → Prop) (win : Prop)
    (cover : ∀ u, u < r → events u → hit r s u i ∧ win) :
    ((List.range r).filter (fun u => decide (events u))).length ≤
      s * (if win then 1 else 0) := by
  have aux (us : List Nat) (good : ∀ u ∈ us, u < r) :
      (us.filter (fun u => decide (events u))).length ≤
      (us.filter (fun u => decide (hit r s u i))).length * (if win then 1 else 0) := by
    induction us with
    | nil => simp
    | cons u t ih =>
      have h := cover u (good u (by simp))
      specialize ih (fun v hv => good v (by simp [hv]))
      by_cases e : events u
      · obtain ⟨a,w⟩ := h e
        simpa [List.filter_cons,e,a,w] using (show
          ((t.filter (fun v => decide (events v))).length + 1) ≤
          (t.filter (fun v => decide (hit r s v i))).length * (if win then 1 else 0) + 1
          from Nat.add_le_add_right ih 1)
      · by_cases a : hit r s u i <;> by_cases w : win <;>
          simp [e,a,w] at ih ⊢ <;> omega
  simpa only [marginal r s i hs hi] using aux (List.range r) (by simp)

end
end LinearMatroid.WindowVolume
