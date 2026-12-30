import LinearMatroid.BatchInsertion

/-! Promote an element one level in a fixed stack of samples.
A first new hit in the parent trial witnessing the old miss
elects a winner, even with arbitrary earlier contractions. -/
namespace LinearMatroid.BatchStack
open LocalTimes PairCert PrefixRebuild
variable {α : Type} {M : Rank α} {lt : α → α → Prop}
variable {C T S K D H : Mask α} {y : α}

theorem direct (E : Ground α) (trans : ∀ a b c, lt a b → lt b c → lt a c)
    (irr : ¬ lt y y) (old : covers M lt C T K S)
    (miss : ¬ spans M (floorSet lt C T K y) y) (past : Sub D K) :
    winners M lt (fun x => C x ∨ D x) T (add y (fun x => S x ∧ ¬ D x)) y := by
  have fail := BatchInsertion.finalMiss (D := D) (H := K) miss past (fun _ a => a)
  exact (BatchInsertion.charged E trans irr old miss past fail).1

theorem detectable (miss : ¬ spans M (floorSet lt C T K y) y)
    (past : Sub D K) (last : Sub H K) :
    ¬ spans M (floorSet lt (fun x => C x ∨ D x) T H y) y :=
  BatchInsertion.finalMiss miss past last

/-- The same odds apply at every nonterminal adjacent pair. -/
theorem promote (q p : Rat) (i : Nat) :
    q * (p*q^i*(1-q)) = p*q^(i+1)*(1-q) := by
  rw [Rat.pow_succ]; grind

/-- First failures in direct children and in children of earlier
trials of the same retained call have different charges. -/
theorem absorb (current nextLevel winners remote : Rat)
    (count : current ≤ 32*(winners + nextLevel/64 + remote)) :
    current ≤ 32*winners + nextLevel/2 + 32*remote := by grind

end LinearMatroid.BatchStack
