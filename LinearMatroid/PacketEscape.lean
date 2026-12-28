import LinearMatroid.ShiftPairs

/-! Unread adjacent pairs survive arbitrary adaptive comparison decoders. -/
namespace LinearMatroid.PacketEscape
open ShiftPairs
variable {α : Type}

inductive Test (α : Type) where
  | stop (guess : Bool × Bool)
  | ask (address : α) (next : Bool → Test α)

def run (answer : α → Bool) : Test α → Bool × Bool
  | .stop g => g
  | .ask a f => run answer (f (answer a))

def seen (x : α) (answer : α → Bool) : Test α → Prop
  | .stop _ => False
  | .ask a f => a = x ∨ seen x answer (f (answer a))

theorem same (x : α) (u v : α → Bool) (agree : ∀ a, a ≠ x → u a = v a)
    (t : Test α) (skip : ¬ seen x u t) :
    ¬ seen x v t ∧ run u t = run v t := by
  induction t with
  | stop g => simp [seen,run]
  | ask a f ih =>
    rw [seen] at skip
    have ne : a ≠ x := fun e => skip (.inl e)
    have h := ih (u a) (fun h => skip (.inr h))
    simp only [seen,run,← agree a ne]
    exact ⟨fun e => e.elim ne h.1, h.2⟩

theorem charge (x : α) (u v : α → Bool) (agree : ∀ a, a ≠ x → u a = v a)
    (t : Test α) (truth : Bool) [Decidable (seen x u t)] :
    2 ≤ loss truth (run u t) + loss (!truth) (run v t) +
      (if seen x u t then 2 else 0) := by
  split
  · omega
  · rename_i skip
    rw [← (same x u v agree t skip).2, flipLoss]; omega

end LinearMatroid.PacketEscape
