import LinearMatroid.Freeze

/-! Independent block solves after a locally maximal connectivity cut. -/
namespace LinearMatroid.LocalCut
open Classical LocalOrder Freeze
noncomputable section
variable {α : Type}

def side (bs : List (Mask α)) : Mask α := fun x => ∃ A ∈ bs, A x

def candidates (M : Rank α) (C : Mask α) (bs : List (Mask α))
    (x : α) (t : List α) := ∃ A ∈ bs, pick M C A x t

/-- Stability under moving one whole block from S to C. -/
def stable (M : Rank α) (C S A : Mask α) :=
  M.r (join C A) + M.r (fun x => S x ∧ ¬ A x) ≤ M.r C + M.r S

theorem bound (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (C S : Mask α) (bs : List (Mask α))
    (dis : bs.Pairwise (fun A B => ∀ x, A x → ¬ B x))
    (sub : Sub (side bs) S) (ok : ∀ A ∈ bs, stable M C S A) :
    tally (candidates M C bs) xs ≤ M.r (side bs) := by
  induction bs with
  | nil =>
    have z (ys : List α) : tally (candidates M C []) ys = 0 := by
      induction ys <;> simp_all [tally,candidates]
    rw [z]; exact Nat.zero_le _
  | cons A bs ih =>
    obtain ⟨sep,d⟩ := List.pairwise_cons.mp dis
    have recB := ih d (fun x ⟨B,h,b⟩ => sub x ⟨B,by simp [h],b⟩)
      (fun B h => ok B (by simp [h]))
    let D : Mask α := fun x => S x ∧ ¬ A x
    have inc : Sub (side bs) D := by
      intro x
      rintro ⟨B,h,b⟩
      exact ⟨sub x ⟨B,by simp [h],b⟩,fun a => sep B h x a b⟩
    have u : join D A = S := by
      funext x
      have ax : A x → S x := fun a => sub x ⟨A,by simp,a⟩
      simp only [join,D]; grind
    have v : join (side bs) A = side (A::bs) := by
      funext x; simp [join,side,or_comm]
    have dec := dr M xs full inc A
    rw [u,v] at dec
    have step := ok A (by simp)
    change M.r (join C A) + M.r D ≤ _ at step
    have cnt := total M C A xs
    rw [show pool C A xs = join C A by funext x; simp [pool,seen,full,join]] at cnt
    have split (ys : List α) : tally (candidates M C (A::bs)) ys ≤
        tally (pick M C A) ys + tally (candidates M C bs) ys := by
      induction ys with
      | nil => exact Nat.le_refl _
      | cons y t ind =>
        have eq : candidates M C (A::bs) y t ↔ pick M C A y t ∨ candidates M C bs y t := by
          simp [candidates]
        simp only [tally,eq]; grind
    have := split xs
    omega

/-- The candidates contain the side optimum. Solving just on those
labels recovers it, and each recovered label wins globally. -/
theorem recover (M : Rank α) (xs : List α) (C : Mask α) (bs : List (Mask α))
    (compl : ∀ x, C x ↔ ¬side bs x) (P : Mask α)
    (report : ∀ x t, (∃ a, xs = a ++ x::t) → (P x ↔ candidates M C bs x t)) :
    ∀ x t, (∃ a, xs = a ++ x::t) →
      (pick M C P x t ↔ pick M C (side bs) x t) ∧
      (pick M C P x t → takeItem M allItems x t) := by
  have sub : ∀ x ∈ xs, P x → side bs x := by
    intro x hx p
    obtain ⟨a,t,e⟩ := List.append_of_mem hx
    obtain ⟨A,h,b⟩ := (report x t ⟨a,e⟩).mp p
    exact ⟨A,h,b.1⟩
  have incl : ∀ x t, (∃ a, xs = a ++ x::t) →
      pick M C (side bs) x t → pick M C P x t := by
    intro x t pos h
    obtain ⟨A,ha,ax⟩ := h.1
    refine ⟨(report x t pos).mpr ⟨A,ha,ax,Rank.smaller ?_ h.2⟩,Rank.smaller ?_ h.2⟩
    · exact fun y u => u.imp_right (fun z => ⟨z.1,A,ha,z.2⟩)
    · obtain ⟨a,e⟩ := pos
      exact fun y u => u.imp_right (fun z => ⟨z.1,sub y (by simp [e,z.1]) z.2⟩)
  have eq := exact_at incl (by
    have a := total M C P xs
    have b := total M C (side bs) xs
    have i : Sub (pool C P xs) (pool C (side bs) xs) :=
      fun y u => u.imp_right (fun z => ⟨z.1,sub y z.1 z.2⟩)
    have c := total M (pool C P xs) (side bs) xs
    rw [show pool (pool C P xs) (side bs) xs = pool C (side bs) xs by
      funext y; simp only [pool]; have := i y; unfold pool at this; grind] at c
    omega)
  intro x t pos
  refine ⟨(eq x t pos).symm,fun p => ?_⟩
  have q := (eq x t pos).mpr p
  refine ⟨trivial,Rank.smaller ?_ q.2⟩
  intro y hy
  by_cases h : side bs y
  · exact .inr ⟨hy.1,h⟩
  · exact .inl ((compl y).mpr h)

/-- A prediction covering both pools misses at most the connectivity.
This part holds even before local improvement of the cut. -/
theorem misses (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (R T : List (Mask α)) (part : ∀ x, side R x ↔ ¬ side T x)
    (P : Mask α) (covers : ∀ x t, (∃ a, xs = a ++ x::t) →
      candidates M (side T) R x t ∨ candidates M (side R) T x t → P x) :
    tally (fun x t => takeItem M allItems x t ∧ ¬P x) xs + M.r allItems ≤
      M.r (side R) + M.r (side T) := by
  let L := pick M (side T) (side R)
  let H := pick M (side R) (side T)
  let G := takeItem M allItems
  have safe (A B : List (Mask α)) (e : ∀ x, side A x ↔ ¬ side B x)
      (x : α) (t : List α) (p : pick M (side B) (side A) x t) :
      G x t ∧ candidates M (side B) A x t := by
    obtain ⟨D,d,a⟩ := p.1
    refine ⟨⟨trivial,Rank.smaller ?_ p.2⟩,D,d,a,Rank.smaller ?_ p.2⟩
    · intro y u
      by_cases b : side B y
      · exact .inl b
      · exact .inr ⟨u.1,(e y).mpr b⟩
    · exact fun y u => u.imp_right (fun z => ⟨z.1,D,d,z.2⟩)
  have aux (ys : List α) (pos : ∃ a, xs = a ++ ys) :
      tally (fun x t => G x t ∧ ¬P x) ys + tally L ys + tally H ys ≤ tally G ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      obtain ⟨a,e⟩ := pos
      have := ih ⟨a ++ [x],by simp [e]⟩
      have l : L x t → G x t ∧ P x := fun h =>
        ⟨(safe R T part x t h).1,covers x t ⟨a,e⟩ (.inl (safe R T part x t h).2)⟩
      have q := safe T R (by intro y; rw [part]; simp) x t
      have r : H x t → G x t ∧ P x := fun h =>
        ⟨(q h).1,covers x t ⟨a,e⟩ (.inr (q h).2)⟩
      have d : L x t → H x t → False := fun h g => (part x).mp h.1 g.1
      simp only [tally]; grind
  have a := aux xs ⟨[],rfl⟩
  have l := total M (side T) (side R) xs
  have h := total M (side R) (side T) xs
  have g := greedy_rank M allItems xs
  rw [show pool (side T) (side R) xs = allItems by
    funext y; simp [pool,seen,full,allItems,part,Classical.em]] at l
  rw [show pool (side R) (side T) xs = allItems by
    funext y; simp [pool,seen,full,allItems,part]; grind] at h
  rw [show seen allItems xs = allItems by funext y; simp [seen,full]] at g
  unfold L H G at a
  omega

/-- p is the local primal rank, q the local dual rank. The dual rank
formula evaluates q using the rank loss on removing this block. -/
theorem orientation (s c moved rest p q width : Nat)
    (flip : moved + rest ≤ c + s)
    (primal : c + p = moved) (dual : q + s = width + rest) :
    p + q ≤ width := by omega

theorem choose (p q r d n : Nat) (h : p + q ≤ n) (rank : r + d = n) :
    p ≤ r ∨ q ≤ d := by omega

end
end LinearMatroid.LocalCut
