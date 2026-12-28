import LinearMatroid.Freeze

/-! Half-reservations for simultaneous distinct replacement nominees. -/
namespace LinearMatroid.NomineeLayers
open Classical Freeze LocalOrder
variable {α : Type} (M : Rank α)

/-- A nominee outside a hyperplane containing its remaining predecessors wins. -/
theorem nominee (A H : Mask α) (x : α) (t : List α)
    (hx : A x) (early : Sub (seen A t) H) (outside : M.r H < M.r (add x H)) :
    takeItem M A x t := ⟨hx, Rank.smaller early outside⟩

/-- Moving reserved copies first can only remove winners from the
exterior compared to deletion alone. -/
theorem forced (C B : Mask α) (x : α) (t : List α)
    (h : pick M C B x t) : takeItem M (join C B) x t := by
  refine ⟨Or.inr h.1,Rank.smaller ?_ h.2⟩
  intro y hy
  exact hy.2.imp_right fun b => ⟨hy.1,b⟩

/-- B is the exterior, C the reserved copies. G describes the original
exterior winners. A deletion scan takes every reservation and every
member of G. If their counts fill the rank, forcing C preserves G. -/
theorem exterior (C B G : Mask α) (xs : List α) (full : ∀ x, x ∈ xs)
    (sep : ∀ x, B x → ¬ C x)
    (budget : sizeOfMask C xs + sizeOfMask G xs = M.r (join C B))
    (indep : M.r C = sizeOfMask C xs)
    (survive : ∀ x t, (x :: t) <:+ xs → join C G x → takeItem M (join C B) x t)
    (disj : ∀ x, G x → B x) :
    tally (fun x t => pick M C B x t ↔ G x) xs = xs.length := by
  let d := takeItem M (join C B)
  have counts (ys : List α) (suffix : ys <:+ xs) :
      sizeOfMask C ys + sizeOfMask G ys ≤ tally d ys ∧
      sizeOfMask C ys + tally (pick M C B) ys ≤ tally d ys ∧
      (sizeOfMask C ys + sizeOfMask G ys = tally d ys →
       sizeOfMask C ys + tally (pick M C B) ys = tally d ys →
       tally (fun x t => pick M C B x t ↔ G x) ys = ys.length) := by
    induction ys with
    | nil => simp [sizeOfMask,tally]
    | cons x t ih =>
      specialize ih ((List.suffix_cons x t).trans suffix)
      have a : C x ∨ G x → d x t := fun h => survive x t suffix h
      have b : pick M C B x t → d x t := forced M C B x t
      have c : pick M C B x t → ¬ C x := fun h => sep x h.1
      have e : G x → ¬ C x := fun h => sep x (disj x h)
      unfold sizeOfMask at *
      simp only [tally,List.length_cons]
      grind
  have g := greedy_rank M (join C B) xs
  have p := total M C B xs
  rw [show seen (join C B) xs = join C B by funext x; simp [seen,full]] at g
  rw [show pool C B xs = join C B by funext x; simp [pool,join,seen,full],indep] at p
  exact (counts xs (List.suffix_refl _)).2.2 (budget.trans g.symm) (p.trans g.symm)

/-- Tight capacity at the reference forbids an incoming transfer
from outside the cut. Counts are measured within the cut. -/
theorem tight (capacity before after : Nat) (inside : Prop) [Decidable inside]
    (sat : before = capacity) (legal : after ≤ capacity)
    (move : after + (if inside then 1 else 0) = before + 1) : inside := by
  split at move <;> simp_all <;> omega

/-- top i is the more expensive endpoint of pair i. For either
receiver in pair i the heaviest donor, allowing self, is top i. -/
theorem decode (price level : α → Nat) (top : Nat → α)
    (donor : α → α → Prop)
    (ordered : ∀ i j, i ≤ j → price (top i) ≤ price (top j))
    (bound : ∀ x, price x ≤ price (top (level x)))
    (cuts : ∀ x y, donor x y → level y ≤ level x)
    (mate : ∀ x, donor x (top (level x)))
    (x : α) : donor x (top (level x)) ∧
      ∀ y, donor x y → price y ≤ price (top (level x)) :=
  ⟨mate x,fun y h => Nat.le_trans (bound y) (ordered _ _ (cuts x y h))⟩

/-- If each extra occurrence in a cut is spanned by its winning
part W, the whole cut is tight. The generating list can repeat. -/
theorem spanCut (W : Mask α) (xs : List α)
    (each : ∀ x ∈ xs, M.r (add x W) = M.r W) :
    M.r (join W (fun y => y ∈ xs)) = M.r W := by
  induction xs with
  | nil => rw [show join W (fun y => y ∈ ([] : List α)) = W by funext y; simp [join]]
  | cons x xs ih =>
    specialize ih fun y h => each y (List.mem_cons_of_mem _ h)
    have e := each x (by simp)
    let U := join W (fun y => y ∈ xs)
    have := M.diminish x W U (fun _ => Or.inl)
    have := M.step x U
    rw [show join W (fun y => y ∈ x :: xs) = add x U by
      funext y; simp [add,U,join,or_left_comm]]
    change M.r U = _ at ih
    omega

end LinearMatroid.NomineeLayers
