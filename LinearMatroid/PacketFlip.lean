import LinearMatroid.PacketAnchors

/-! Force a single fine anchor back into a coarse proxy. -/
namespace LinearMatroid.PacketFlip
open PacketSplice SwapComponents Classical
noncomputable section
variable {α β γ : Type}

/-- Forcing the fine maximiser in x's pool restores x but cannot
change y if the restored key is earlier than y's coarse clock. -/
theorem restore {fine coarse s : α → Nat} {x y : α}
    (sep : fine x < coarse y) (hit : fine x ≤ s x)
    (low : ∀ z, coarse z ≤ s z) (high : ∀ z, s z ≤ fine z)
    (only : ∀ z, s z ≤ max (coarse z) (fine x)) :
    s x = fine x ∧ s y = coarse y := by
  have := high x
  have := low y
  have := only y
  omega

/-- One fixed pair. Its witness occurs either on these coins or after
flipping a fixed coin. Strict inversions suffice, even with tied clocks. -/
theorem flip {n : Nat} {id fine : α → Nat} {M : Rank α}
    (cap : ∀ z, id z < n) (x y : α) (t : β → α → Nat) (toggle : β → β)
    (high : ∀ b z, t b z ≤ fine z)
    (force : ∀ b, t b x ≠ fine x →
      fine x ≤ t (toggle b) x ∧ ∀ z, t b z ≤ t (toggle b) z ∧
        t (toggle b) z ≤ max (t b z) (fine x))
    (b : β) (sep : fine x < t b y) (lost : ¬win M (key n id fine) x)
    (won : win M (key n id (t b)) y) :
    ∃ c, (c = b ∨ c = toggle b) ∧ t c x < t c y ∧
      ¬win M (key n id (t c)) x ∧ win M (key n id (t c)) y := by
  by_cases h : t b x = fine x
  · exact ⟨b,.inl rfl,h.symm ▸ sep,
      (PacketAnchors.witness cap (fun z => Nat.le_refl (t b z))
        (high b) x y h rfl sep lost won).2⟩
  obtain ⟨hit,move⟩ := force b h
  have low := fun z => (move z).1
  obtain ⟨a,d⟩ := restore sep hit low (high _) (fun z => (move z).2)
  exact ⟨toggle b,.inr rfl,by omega,
    (PacketAnchors.witness cap low (high _) x y a d sep lost won).2⟩

def total (xs : List β) (f : β → Nat) := (xs.map f).sum

theorem addTotal (xs : List β) (f g : β → Nat) :
    total xs (fun b => f b + g b) = total xs f + total xs g := by
  induction xs <;> simp [total] at * <;> omega

theorem commute (xs : List β) (ys : List γ) (f : β → γ → Nat) :
    total xs (fun b => total ys (f b)) =
      total ys (fun e => total xs (fun b => f b e)) := by
  induction xs with
  | nil =>
    induction ys <;> simp [total] at * <;> omega
  | cons b bs ih =>
    have u := addTotal ys (f b) (fun e => total bs (fun c => f c e))
    simp [total] at *
    omega

theorem sumBound (xs : List β) (f g : β → Nat) (h : ∀ b, f b ≤ g b) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons b bs ih => exact Nat.add_le_add (h b) ih

/-- Each edge may use its own permutation of the uniform coin space.
The witness budget is joint, evaluated separately on each outcome. -/
theorem charge (coins : List β) (edges : List γ) (bad inv : β → γ → Nat)
    (budget : β → Nat) (toggle : γ → β → β)
    (fair : ∀ e, (coins.map (toggle e)).Perm coins)
    (flipBound : ∀ b e, bad b e ≤ inv b e + inv (toggle e b) e)
    (cover : ∀ b, total edges (inv b) ≤ budget b) :
    total coins (fun b => total edges (bad b)) ≤ 2 * total coins budget := by
  let other := fun b e => inv (toggle e b) e
  have perm (e : γ) : total coins (fun b => other b e) = total coins (fun b => inv b e) := by
    have aux {a b : List Nat} (p : a.Perm b) : a.sum = b.sum := by
      induction p with
      | nil => rfl
      | cons | swap | trans => (try simp only [List.sum_cons] at *) <;> omega
    simpa [total, other, Function.comp_def] using
      aux ((fair e).map (fun b => inv b e))
  have same : total coins (fun b => total edges (other b)) =
      total coins (fun b => total edges (inv b)) := by
    rw [commute coins edges other, commute coins edges inv]
    exact congrArg (total edges) (funext perm)
  have h := sumBound coins (fun b => total edges (bad b))
    (fun b => total edges (inv b) + total edges (other b)) (by
      intro b
      rw [← addTotal]
      exact sumBound edges _ _ (flipBound b))
  rw [addTotal, same] at h
  have := sumBound coins _ _ cover
  omega

end
end LinearMatroid.PacketFlip
