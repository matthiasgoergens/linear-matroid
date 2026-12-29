import LinearMatroid.ImprovingCuts
import LinearMatroid.BatchCover

/-! Reserve a single set across all roles. A contracted winner cannot
be in the reserve, so its rank is paid just once. -/
namespace LinearMatroid.RankBatch
open Classical ChainRange RangeUnion AnchorRounds BatchDistance BatchGraph
open LocalOrder Freeze
noncomputable section
variable {α : Type} {p : Rel α} {a : α → Nat} {n : Nat}

def safe (p : Rel α) (a : α → Nat) (R W : Mask α) : Rel α :=
  fun y z => W y ∧ ¬W z ∧ ¬R z ∧ ∀ x, ¬R x → p x y → a x < a z

def charged (M : Rank α) (R W : Mask α) (a : α → Nat) : Mask α :=
  fun x => W x ∧ (R x ∨ ¬win M (earlier a) x)

def gained (M : Rank α) (u v : α → Nat) : Mask α :=
  fun x => ¬win M (earlier u) x ∧ win M (earlier v) x

/-- The charged count is misses plus reserved correct predictions.
Its bound accounts for arbitrary prediction size via the rank term. -/
theorem bound (M : Rank α) (R W : Mask α)
    (xs : List α) (full : ∀ x, x ∈ xs) (P : Strict p) (orig : Input p n a)
    (support : ∀ z, ¬W z → ¬R z →
       let D := fun y => R y ∨ safe p a R W y z;
       M.r (add z D) ≤ M.r D) :
    ∃ u v, Batch p (fun x z => a x < a z ∧ ¬R z) (safe p a R W) u v ∧
      ∀ ys : List α, (∀ x, x ∈ ys) →
      (∀ x t, (∃ pre, ys = pre ++ x::t) → ∀ y, y ∈ t ↔ v y < v x) →
      sizeOfMask (charged M R W a) ys + M.r allItems ≤
        M.r R + sizeOfMask W ys + sizeOfMask (gained M u v) ys := by
  obtain ⟨u,v,h⟩ := BatchCover.prepare (s := safe p a R W) xs full P R W orig
    (fun _ _ e => ⟨e.1,e.2.1,e.2.2.1⟩) (fun x _ _ m e w => w.2.2.2 x m e)
  refine ⟨u,v,h,?_⟩
  intro ys all sorted
  have count (zs : List α) (suffix : ∃ pre, ys = pre ++ zs) :
      sizeOfMask (charged M R W a) zs + tally (pick M R allItems) zs ≤
        sizeOfMask W zs + sizeOfMask (gained M u v) zs := by
    induction zs with
    | nil => simp [sizeOfMask,tally]
    | cons x t ih =>
      obtain ⟨pre,e⟩ := suffix
      specialize ih ⟨pre ++ [x], by simp [e]⟩
      have tail := sorted x t ⟨pre,e⟩
      have imp (q : pick M R allItems x t) : W x ∧ (charged M R W a x → gained M u v x) := by
        have out : ¬R x := by
          intro m
          have eq : add x (pool R allItems t) = pool R allItems t := by
            funext y; simp [add,pool]; grind
          have w := q.2
          rw [eq] at w
          exact Nat.lt_irrefl _ w
        constructor
        · apply Classical.byContradiction; intro bad
          apply Nat.not_lt.mpr (support x bad out)
          refine Rank.smaller ?_ q.2
          intro y m
          exact Or.imp id (fun l => ⟨(tail y).2 (h.new y x l),trivial⟩) m
        · intro c
          refine ⟨?_,Rank.smaller (fun y l => Or.inr ⟨(tail y).2 l,trivial⟩) q.2⟩
          intro w
          exact c.2.resolve_left out (Rank.smaller (fun y l => h.old y x ⟨l,out⟩) w)
      have inside : charged M R W a x → W x := fun e => e.1
      simp only [sizeOfMask,tally] at *
      grind
  have t := total M R allItems ys
  rw [show pool R allItems ys = allItems by funext x; simp [pool,seen,allItems,all]] at t
  have := count ys ⟨[],rfl⟩
  omega

def supports (M : Rank α) (p : Rel α) (a : α → Nat) (R W : Mask α) :=
  ∀ z, ¬W z → ¬R z →
    let D := fun y => R y ∨ safe p a R W y z
    M.r (add z D) ≤ M.r D

/-- The ordinary hitting condition implies the contracted support test. -/
theorem ofHits (M : Rank α) (R W : Mask α) (e : Rel α)
    (side : ∀ y z, e y z → W y)
    (span : ∀ z, ¬W z → M.r (add z (fun y => e y z)) ≤ M.r (fun y => e y z))
    (hits : ∀ x y z, p x y → e y z → a z ≤ a x → R x ∨ R y ∨ R z) :
    supports M p a R W := by
  intro z out live
  apply Nat.le_of_not_gt
  intro h
  apply Nat.not_lt_of_ge (span z out)
  refine Rank.smaller ?_ h
  intro y yz
  by_cases ry : R y
  · exact .inl ry
  refine .inr ⟨side y z yz,out,live,?_⟩
  intro x rx xy
  exact Nat.lt_of_not_ge (fun l => (hits x y z xy yz l).elim rx (fun w => w.elim ry live))

/-- Every element that raises rank over U has an earlier or equal
greedy winner outside U. -/
theorem escape (M : Rank α) (U : Mask α) (xs : List α) (full : ∀ x, x ∈ xs)
    (z : α) (gain : M.r U < M.r (add z U)) :
    ∃ y, a y ≤ a z ∧ win M (earlier a) y ∧ ¬U y := by
  suffices aux : ∀ k, ∀ x, a x < k → M.r U < M.r (add x U) →
      ∃ y, a y ≤ a x ∧ win M (earlier a) y ∧ ¬U y from
    aux (a z + 1) z (by omega) gain
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro x l g
    by_cases h : ∃ y, a y < a x ∧ M.r U < M.r (add y U)
    · obtain ⟨y,t,u⟩ := h
      obtain ⟨j,b,c,d⟩ := ih y (by omega) u
      exact ⟨j,by omega,c,d⟩
    let t := xs.filter (fun y => decide (a y < a x))
    have mem (y) : y ∈ t ↔ a y < a x := by simp [t,full]
    have w := ImprovingCuts.close M U x t g (fun y m =>
      Nat.le_of_not_gt fun r => h ⟨y,(mem y).mp m,r⟩)
    rw [show seen allItems t = (fun y => earlier a y x) by
      funext y; simp [seen,allItems,mem,earlier]] at w
    refine ⟨x,Nat.le_refl _,w,?_⟩
    intro ux
    rw [show add x U = U by funext i; simp [add]; grind] at g
    exact Nat.lt_irrefl _ g

/-- Missing winners always suffice as the reserve, even for a
prediction that is not independent. -/
theorem actual (M : Rank α) (W : Mask α) (xs : List α) (full : ∀ x, x ∈ xs)
    (orig : Input p n a) :
    supports M p a (fun x => win M (earlier a) x ∧ ¬W x) W := by
  let R := fun x => win M (earlier a) x ∧ ¬W x
  intro z out live
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨y,l,w,off⟩ := escape (a := a) M (fun y => R y ∨ safe p a R W y z) xs full z h
  by_cases good : W y
  · exact off (.inr ⟨good,out,live,fun x _ e => Nat.lt_of_lt_of_le (orig.ord x y e) l⟩)
  exact off (.inl ⟨w,good⟩)

end
end LinearMatroid.RankBatch
