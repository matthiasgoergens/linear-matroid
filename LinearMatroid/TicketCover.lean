import LinearMatroid.PivotCover

/-! Short ticket prefixes for asymmetric comparison covers. -/
namespace LinearMatroid.TicketCover
open PivotCover
variable {α : Type} (adj : α → α → Prop)

/-- Once touched, a vertex never contributes another pivot. -/
theorem repeatSkip (s : α → Prop) (x : α) (a b : List α) (h : x ∈ a) :
    kept adj s (a ++ x :: b) = kept adj s (a ++ b) := by
  have gone : ¬ live adj s a x := by
    induction a generalizing s with
    | nil => contradiction
    | cons y ys ih =>
      rcases List.mem_cons.mp h with rfl|m
      · exact fun e => (shrink adj (step adj s x) ys x e).2.1 rfl
      · exact ih _ m
  have same : step adj (live adj s a) x = live adj s a := by
    funext z
    by_cases e : z = x <;> simp [step,e,gone]
  rw [PivotCover.split,PivotCover.split adj s a b,kept]
  simp [gone,same]

/-- Insert a fast ticket in any slot of a surviving prefix. The
ticket kills the other endpoint, regardless of the displaced suffix. -/
theorem hit (s : α → Prop) (x y : α) (a b c : List α)
    (edge : adj x y) (lx : live adj s (a ++ b) x) (ly : live adj s (a ++ b) y) :
    kills adj s x y (a ++ x :: c) := by
  induction a generalizing s with
  | nil => exact Or.inl ⟨rfl,shrink adj s b x lx,shrink adj s b y ly,edge⟩
  | cons z zs ih => exact Or.inr (ih _ lx ly)

/-- The earlier of two adjacent tickets decides the direction only
when both labels are still live. -/
theorem first (s : α → Prop) (x y : α) (a b : List α)
    (edge : adj x y) (fresh : x ∉ a) :
    kills adj s x y (a ++ x :: b) ↔ live adj s a x ∧ live adj s a y := by
  induction a generalizing s with
  | nil =>
    refine ⟨fun h => alive adj _ _ _ _ h,fun h => Or.inl ⟨rfl,h.1,h.2,edge⟩⟩
  | cons z zs ih =>
    simp only [List.mem_cons,not_or] at fresh
    rw [List.cons_append,kills]
    exact ⟨fun h => (ih _ fresh.2).mp (h.resolve_left (fun k => fresh.1 k.1.symm)),
      fun h => Or.inr ((ih _ fresh.2).mpr h)⟩

/-- h = ceiling(N/D) for a nonempty ticket population. -/
theorem budget (n N D : Nat) (pos : 0 < D) (nonempty : 0 < N) (cap : N ≤ n*D) :
    (N-1)/D+1 ≤ n ∧ N ≤ ((N-1)/D+1)*D := by
  have a := Nat.div_lt_iff_lt_mul pos |>.mpr (show N-1 < n*D by omega)
  have b := Nat.mod_lt (N-1) pos
  have c := Nat.mod_add_div (N-1) D
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm _ D]
  omega

/-- Double counting with at most N preimages per hit. -/
theorem charge (h N D survivors hits : Nat) (pos : 0 < N)
    (cover : N ≤ h*D) (fibres : h*D*survivors ≤ N*hits) : survivors ≤ hits :=
  Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.mul_le_mul_right survivors cover) fibres) pos

/-- Row ticket mass surviving outside a hidden cut. All masses
may be multiplied by the common number of tapes. -/
theorem localMass (total kept retired exceptions keys D : Nat)
    (partition : total = kept + retired)
    (flow : retired ≤ exceptions + D*keys) :
    total ≤ kept + exceptions + D*keys := by omega

/-- p = 1/j, g desired named targets, h shared blockers, m rows.
The score pays 96 times the expected size of the suspension. -/
theorem score (g h m kept cost j : Nat) (pos : 0 < j)
    (miss : g ≤ kept + j*h) (paid : j*cost ≤ m)
    (few : 4*(j*h) ≤ g) (small : 384*m ≤ j*g) :
    g + 192*cost ≤ 2*kept := by
  have aux : 384*cost ≤ g := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_left_comm]
    omega
  omega

end LinearMatroid.TicketCover
