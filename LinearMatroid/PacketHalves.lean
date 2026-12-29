import LinearMatroid.WindowLoss

/-! Reversible packet cuts bound the majority margin even for a common
candidate set found from all local block orders. -/
namespace LinearMatroid.PacketHalves
open Classical WindowLoss
noncomputable section
variable {α : Type}

def hits (M : Rank α) (U : Mask α) (xs : List α) :=
  tally (fun x t => takeItem M allItems x t ∧ U x) xs

theorem account (M : Rank α) (U : Mask α) (xs : List α) :
    loss M U xs + hits M U xs = val M xs := by
  unfold loss hits val
  rw [← greedy_rank]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [tally]
    grind

/-- The set U may differ across transcripts. Only these two orders
must share the same U. No feasibility or closure assumption on U. -/
theorem margin (M : Rank α) (U : Mask α) (ws : List (List α × List α))
    (w : Nat) (ok : ∀ b, w ≤ hits M U (run b ws)) :
    cost M ws + 2*w ≤ val M (run false ws) + sizeOfMask U (run false ws) := by
  have eq : val M (run true ws) = val M (run false ws) := by
    unfold val
    rw [show seen allItems (run true ws) = seen allItems (run false ws) by
      funext x; simp [seen,same]]
  have := lower M U ws
  have a := account M U (run false ws)
  have b := account M U (run true ws)
  have := ok true
  have := ok false
  omega

/-- Sum of per-packet upper bounds on twice the slice rank minus
the two side ranks. -/
inductive Bill (M : Rank α) : List (List α × List α) → Nat → Prop
  | nil : Bill M [] 0
  | cons {a b : List α} {ws d z} (tail : Bill M ws d)
      (small : let t := run false ws
               2 * val M (a ++ b ++ t) ≤ val M (a ++ t) + val M (b ++ t) + z) :
      Bill M ((a,b)::ws) (d+z)

theorem deficit (M : Rank α) {ws : List (List α × List α)} {d : Nat}
    (h : Bill M ws d) : val M (run false ws) ≤ cost M ws + d := by
  induction h with
  | nil =>
    simp [val,run,cost,show seen (α := α) allItems [] = fun _ => False by
      funext x; simp [seen],M.zero]
  | @cons a b ws d z tail small ih =>
    simp only [run,cost,Bool.false_eq_true,ite_false,List.append_assoc] at *
    omega

theorem rowScore (M : Rank α) (U : Mask α) (ws : List (List α × List α))
    (s h d : Nat) (ok : ∀ b, s ≤ hits M U (run b ws))
    (small : sizeOfMask U (run false ws) ≤ s+h) (bill : Bill M ws d) :
    s ≤ h+d := by
  have := margin M U ws s ok
  have := deficit M bill
  omega

/-- On 2b labels, one side just crossing b overshoots by at most a.
Every subset loses at most e from its uniform rank. -/
theorem packet (b a e u v r t : Nat) (sum : u+v = 2*b)
    (lo : b ≤ u) (hi : u ≤ b+a)
    (left : min u b ≤ r+e) (right : min v b ≤ t+e) :
    2*b ≤ r+t+(a+2*e) := by omega

/-- Two internal forward pairs on one truthful list force the
chronology of the packets by the positions of their sources. -/
theorem chronology (source target time : α → Nat)
    (pair : ∀ x, source x < target x)
    (truth : ∀ x y, source x < target y → time x ≤ time y)
    {x y : α} (order : time x < time y) : source x < source y := by
  have := pair x
  apply Classical.byContradiction
  intro bad
  have := truth y x (by omega)
  omega

/-- An interleaving is identified by the sequence of list names.
The order on each list is fixed. -/
theorem readMerge {β : Type} (name : α → β) (xs ys : List α)
    (names : xs.map name = ys.map name)
    (parts : ∀ i, xs.filter (fun x => decide (name x = i)) =
                  ys.filter (fun x => decide (name x = i))) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using names.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at names
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at names
      have a := parts (name x)
      simp [← names.1] at a
      have e : x = y := a.1
      subst y
      refine congrArg _ (ih ys names.2 ?_)
      intro i
      have z := parts i
      by_cases h : name x = i <;> simp [h] at z <;> exact z

end
end LinearMatroid.PacketHalves
