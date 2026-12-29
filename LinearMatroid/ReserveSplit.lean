import LinearMatroid.Freeze

/-! Local reserve splits. A transfer test for outsiders implies a
pointwise inclusion of the two greedy anchor scans. -/
namespace LinearMatroid.ReserveSplit
open Classical Freeze LocalOrder
variable {α : Type}

/-- If y raises rank over D but not over P with reserves, some reserve
is free over D and can be dropped after adding y. -/
theorem bridge (M : Rank α) (y : α) (rs : List α) (P D : Mask α)
    (sub : Sub P D) (win : M.r D < M.r (add y D))
    (lose : M.r (add y (join P (fun x => x ∈ rs))) ≤ M.r (join P (fun x => x ∈ rs))) :
    ∃ x, x ∈ rs ∧ M.r D < M.r (add x D) ∧
      M.r (add x (add y (join P (fun z => z ∈ rs ∧ z ≠ x)))) ≤
        M.r (add y (join P (fun z => z ∈ rs ∧ z ≠ x))) := by
  induction rs generalizing P D with
  | nil =>
    rw [show join P (fun x => x ∈ ([] : List α)) = P by funext z; simp [join]] at lose
    exact False.elim (Nat.not_lt_of_ge lose (Rank.smaller sub win))
  | cons x rs ih =>
    let U := join P (fun z => z ∈ rs)
    rw [show join P (fun z => z ∈ x::rs) = add x U by
      funext z; simp [U,join,add]; grind] at lose
    by_cases hx : M.r D < M.r (add x D)
    · by_cases h : M.r U < M.r (add y U)
      · have eq : add y (add x U) = add x (add y U) := by
          funext z; simp [add,or_left_comm]
        rw [eq] at lose
        have := M.step x U
        have hn : x ∉ rs := by
          intro hit
          have e : add x U = U := by
            funext z; simp [U,join,add]; grind
          rw [← eq,e] at lose
          omega
        refine ⟨x,by simp,hx,?_⟩
        rw [show join P (fun z => z ∈ x::rs ∧ z ≠ x) = U by
          funext z; simp [join,U]; grind]
        omega
      obtain ⟨z,hz,a,b⟩ := ih P D sub win (Nat.le_of_not_gt h)
      refine ⟨z,by simp [hz],a,Nat.le_of_not_gt (fun h' => Nat.not_lt_of_ge b
        (Rank.smaller ?_ h'))⟩
      intro w; simp [add,join]; grind
    · have w : M.r (add x D) < M.r (add y (add x D)) := by
        have := (M.step x (add y D)).1
        rw [show add y (add x D) = add x (add y D) by funext z; simp [add,or_left_comm]]
        omega
      have e : join (add x P) (fun z => z ∈ rs) = add x U := by
        funext z; simp [join,U,add,or_assoc]
      obtain ⟨z,hz,a,b⟩ := ih (add x P) (add x D) (fun _ h => Or.imp id (sub _) h)
        w (by rw [e]; exact lose)
      have ne : z ≠ x := by
        intro eq
        subst z
        simp [show add x (add x D) = add x D by funext z; simp [add]] at a
      refine ⟨z,by simp [hz],Rank.smaller (fun _ h => Or.inr h) a,?_⟩
      rw [show join P (fun v => v ∈ x::rs ∧ v ≠ z) =
        join (add x P) (fun v => v ∈ rs ∧ v ≠ z) by funext v; simp [join,add]; grind]
      exact b

/-- A reserve free before an anchor on the left must remain essential
through that anchor on the right, by strict preference against transfers. -/
def Strict (M : Rank α) (D : Mask α) (rs : List α) (y : α) (tail : List α) : Prop :=
  ∀ x, x ∈ rs →
    M.r (pool D (fun _ => True) tail) < M.r (add x (pool D (fun _ => True) tail)) →
    let Q := add y (join (seen (fun _ => True) tail) (fun z => z ∈ rs ∧ z ≠ x))
    M.r Q < M.r (add x Q)

theorem inclusion (M : Rank α) (D : Mask α) (rs : List α) (y : α) (tail : List α)
    (h : Strict M D rs y tail)
    (p : pick M D (fun _ => True) y tail) :
    pick M (fun x => x ∈ rs) (fun _ => True) y tail := by
  refine ⟨trivial,?_⟩
  let P := seen (fun _ => True) tail
  rw [show pool (fun x => x ∈ rs) (fun _ => True) tail = join P (fun x => x ∈ rs)
    by funext z; simp [P,pool,join,or_comm]]
  apply Classical.byContradiction
  intro a
  obtain ⟨x,hx,free,drop⟩ := bridge M y rs P _ (fun _ b => Or.inr b) p.2 (Nat.le_of_not_gt a)
  exact Nat.not_lt_of_ge drop (h x hx free)

theorem half (M : Rank α) (D : Mask α) (rs ys : List α) (m j d : Nat)
    (strict : ∀ y tail, (y::tail).IsSuffix ys → Strict M D rs y tail)
    (ld : M.r D + m = d + j) (rd : M.r (fun x => x ∈ rs) + j = d)
    (left : d ≤ M.r (pool D (fun _ => True) ys))
    (right : M.r (pool (fun x => x ∈ rs) (fun _ => True) ys) ≤ d) :
    m ≤ 2*j := by
  have a := total M D (fun _ => True) ys
  have b := total M (fun x => x ∈ rs) (fun _ => True) ys
  suffices tally (pick M D (fun _ => True)) ys ≤
      tally (pick M (fun x => x ∈ rs) (fun _ => True)) ys by omega
  clear a b left right
  induction ys with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    have aa := inclusion M D rs y ys (strict y ys (by exact ⟨[],rfl⟩))
    have bb := ih (fun z t st => strict z t (by
      obtain ⟨w,hw⟩ := st
      exact ⟨y::w,by simp [hw]⟩))
    rw [tally,tally]
    split <;> split <;> grind

/-- The two marginal rank sums are prefix lengths. A lexicographic
local maximum allows a tie only on the chosen side. -/
theorem transfer (old new gain cost j k : Nat)
    (delta : new + cost = old + gain)
    (optimal : new < old ∨ (new = old ∧ k ≤ j)) :
    gain ≤ cost ∧ (j < k → gain < cost) := by omega

/-- A cheap reply wins even against the other tested outsiders.
A dear reply loses even with just the reserves and cheaper anchors. -/
theorem probe (M : Rank α) (x : α) (L R U V : Mask α)
    (free : M.r L < M.r (add x L)) (blocked : M.r (add x R) ≤ M.r R)
    (cheap : Sub U L) (dear : Sub R V) :
    M.r U < M.r (add x U) ∧ M.r (add x V) ≤ M.r V :=
  ⟨Rank.smaller cheap free,Nat.le_of_not_gt fun h => Nat.not_lt_of_ge blocked (Rank.smaller dear h)⟩

end LinearMatroid.ReserveSplit
