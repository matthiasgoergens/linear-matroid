import LinearMatroid.LayoutSlack

/-! Compare a three-block restriction/contraction with hidden cuts
through the preceding and following blocks. -/
namespace LinearMatroid.BufferedLayout
open Classical LocalOrder LayoutSlack
noncomputable section
variable {α : Type} (M : Rank α) (xs : List α)

def O : Mask α := fun _ => False

theorem loss (full : ∀ x, x ∈ xs) {L E : Mask α} (le : Sub L E) :
    tally (fun x t => ¬L x ∧ pick M O E x t ∧ ¬pick M L E x t) xs ≤
      deficit M xs O L E := by
  have diff (ys : List α) :
      tally (fun x t => ¬L x ∧ pick M O E x t ∧ ¬pick M L E x t) ys +
        tally (pick M L E) ys = outside M ys O L E := by
    induction ys with
    | nil => rfl
    | cons x t ih =>
      have imp (h : pick M L E x t) : ¬L x ∧ pick M O E x t := by
        refine ⟨?_,h.1,Rank.smaller (fun y u => Or.imp (fun f => False.elim f) id u) h.2⟩
        intro hx
        have e : add x (pool L E t) = pool L E t := by
          funext y
          apply propext
          exact ⟨fun z => z.elim (fun eq => .inl (eq.symm ▸ hx)) id, Or.inr⟩
        have := h.2
        rw [e] at this
        omega
      simp only [outside,tally] at *
      split <;> split <;> split <;> grind
  have u := balance M xs full (A := O) (D := E) (fun _ h => False.elim h) L
  have v := total M L E xs
  have eq : pool L E xs = E := by
    funext x
    simp [pool,seen,full,or_iff_right_of_imp (le x)]
  rw [eq] at v
  have := diff xs
  unfold deficit
  omega

theorem countMono (f g : α → List α → Prop) (h : ∀ x t, f x t → g x t) :
    tally f xs ≤ tally g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have := h x t
    simp only [tally]
    split <;> split <;> grind

theorem window (full : ∀ x, x ∈ xs) {A L C R D E : Mask α}
    (al : Sub A L) (le : Sub L E) (cd : Sub C D) (cr : Sub C R)
    (rd : Sub R D) (de : Sub D E) :
    let middle := fun x => ¬ L x ∧ C x
    let win := pick M O E
    let forecast := pick M A D
    tally (fun x t => middle x ∧ win x t ∧ ¬forecast x t) xs ≤ deficit M xs O L E ∧
    tally (fun x t => middle x ∧ forecast x t ∧ ¬win x t) xs ≤ deficit M xs O R E := by
  dsimp only
  constructor
  · refine Nat.le_trans (countMono xs _ _ ?_) (loss M xs full le)
    intro x t h
    refine ⟨h.1.1,h.2.1,fun u => h.2.2 ⟨cd x h.1.2,Rank.smaller ?_ u.2⟩⟩
    exact fun y v => Or.imp (al y) (fun z => ⟨z.1,de y z.2⟩) v
  · have eq := additions M xs full (A := O) (fun _ h => False.elim h)
      (fun y h => de y (rd y h))
    rw [← eq]
    apply countMono
    intro x t h
    refine ⟨⟨cr x h.1.2,Rank.smaller ?_ h.2.1.2⟩,h.2.2⟩
    exact fun y v => Or.imp (fun f => False.elim f) (fun z => ⟨z.1,rd y z.2⟩) v

end
end LinearMatroid.BufferedLayout

namespace LinearMatroid.BufferedLayout
open Classical LocalOrder LayoutSlack
noncomputable section
variable {α : Type} (M : Rank α) (xs : List α)

/-- Any prefix X can use any hidden cut Z. Only winners missing from
Z and losers added to Z (when moving from Z to X) cost anything. -/
theorem move (full : ∀ x, x ∈ xs) (X Z E : Mask α) :
    let win := pick M O E
    deficit M xs O X E ≤ deficit M xs O Z E +
      tally (fun x t => Z x ∧ ¬X x ∧ win x t) xs +
      tally (fun x t => X x ∧ ¬Z x ∧ ¬win x t) xs := by
  intro win
  have eq : pool X Z xs = pool Z X xs := by
    funext x; simp [pool,seen,full,or_comm]
  have a := total M X Z xs
  have b := total M Z X xs
  rw [eq] at a
  have counts (ys : List α) :
      tally (pick M Z X) ys + inside M ys O Z E ≤ inside M ys O X E +
        tally (fun x t => Z x ∧ ¬X x ∧ win x t) ys +
        tally (fun x t => X x ∧ ¬Z x ∧ ¬win x t) ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have imp (h : pick M Z X x t) : X x ∧ ¬Z x := by
        refine ⟨h.1,fun hx => ?_⟩
        have e : add x (pool Z X t) = pool Z X t := by
          funext y
          apply propext
          exact ⟨fun z => z.elim (fun z => .inl (z.symm ▸ hx)) id, Or.inr⟩
        have := h.2
        rw [e] at this
        omega
      simp only [inside,tally,win] at *
      by_cases u : X x <;> by_cases v : Z x <;> by_cases w : pick M O E x t <;>
        simp [u,v,w] <;> split <;> grind
  have := counts xs
  unfold deficit
  omega

theorem scanBound (h seam miss extra other depth : Nat)
    (s : seam ≤ h) (m : miss ≤ h) (e : extra ≤ h) (o : other ≤ h)
    (cost : depth ≤ seam + miss + extra + other) : depth ≤ 4*h := by omega

end
end LinearMatroid.BufferedLayout
