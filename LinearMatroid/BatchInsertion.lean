import LinearMatroid.BatchRebuild

/-! Reinserting a failure into the sampled call. The final cover
witnesses a win even after any earlier retry contractions. -/
namespace LinearMatroid.BatchInsertion
open LocalTimes PairCert PrefixRebuild
variable {α : Type} {M : Rank α} {lt : α → α → Prop}
variable {C T S K D H : Mask α} {y : α}

theorem charged (E : Ground α) (trans : ∀ a b c, lt a b → lt b c → lt a c)
    (irr : ¬ lt y y) (old : covers M lt C T K S)
    (miss : ¬ spans M (floorSet lt C T K y) y) (past : Sub D K)
    (first : ¬ spans M (floorSet lt (fun x => C x ∨ D x) T H y) y) :
    winners M lt (fun x => C x ∨ D x) T (add y (fun x => S x ∧ ¬ D x)) y ∧
    ¬ spans M (floorSet lt (fun x => C x ∨ D x) T H y) y := by
  refine ⟨hit (H := K) E trans irr ?_ ?_, first⟩
  · intro z hz inc
    apply old z hz.1
    apply Rank.smaller _ inc
    simp only [Sub, floorSet]
    grind
  · intro pos
    apply miss
    intro inc
    apply pos
    apply Rank.smaller _ inc
    simp only [Sub, floorSet] at *
    grind

theorem finalMiss (miss : ¬ spans M (floorSet lt C T K y) y)
    (past : Sub D K) (last : Sub H K) :
    ¬ spans M (floorSet lt (fun x => C x ∨ D x) T H y) y := by
  intro pos
  apply miss
  intro inc
  apply pos
  apply Rank.smaller _ inc
  simp only [Sub, floorSet] at *
  grind

/-- At q=1/32 the absent/present odds are 31. Each further
required exclusion costs an extra factor of 32/31. -/
theorem odds (mass : Rat) (i : Nat) :
    (31/32 : Rat)*mass = 32*(32/31 : Rat)^i *
        (1/32 * (31/32 : Rat)^(i+1) * mass) := by
  induction i generalizing mass with
  | zero => simp; grind
  | succ i ih =>
    rw [Rat.pow_succ (32/31 : Rat), Rat.pow_succ (31/32 : Rat) (i+1)]
    have := ih mass
    grind

/-- The net loss of outsider count at a call includes the
progress paid on retries. -/
theorem credit (d sample residual b loss later : Rat)
    (small : sample ≤ d) (drop : residual ≤ d-b)
    (eqn : 2*loss = d-sample + d-residual + later) :
    b + later ≤ 2*loss := by grind

end LinearMatroid.BatchInsertion
