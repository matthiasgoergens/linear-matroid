import LinearMatroid.Cover

/-! Rank-only form of the local entropy reduction. Lists are expensive
first. All rank tests use the cheaper tail, with a fixed contracted set. -/
namespace LinearMatroid.LocalOrder
open Classical
noncomputable section
variable {α : Type}

def pool (C A : Mask α) (t : List α) : Mask α := fun y => C y ∨ seen A t y

def pick (M : Rank α) (C A : Mask α) (x : α) (t : List α) :=
  A x ∧ M.r (pool C A t) < M.r (add x (pool C A t))

theorem total (M : Rank α) (C A : Mask α) (t : List α) :
    M.r C + tally (pick M C A) t = M.r (pool C A t) := by
  induction t with
  | nil =>
    have e : pool C A [] = C := by funext x; simp [pool,seen]
    rw [e,tally,Nat.add_zero]
  | cons x t ih =>
    rw [tally, Nat.add_left_comm,ih]
    by_cases h : A x
    · have e : pool C A (x::t) = add x (pool C A t) := by
        funext y; by_cases u : y = x
        · subst y; simp [pool,seen,add,h]
        simp [pool,seen,add,u]
      rw [e]
      simp only [pick,h,true_and]
      have := M.step x (pool C A t)
      split <;> omega
    · have e : pool C A (x::t) = pool C A t := by
        funext y; by_cases u : y = x
        · subst y; simp [pool,seen,h]
        simp [pool,seen,u]
      simp [e,pick,h]

def lower (M : Rank α) (A : Mask α) := pick M (fun y => ¬ A y) A
def upper (M : Rank α) (A : Mask α) := takeItem M A

theorem sandwich (M : Rank α) (A : Mask α) (x : α) (t : List α) (hx : A x) :
    (lower M A x t → takeItem M allItems x t) ∧
    (takeItem M allItems x t → upper M A x t) := by
  refine ⟨fun a => ⟨trivial,Rank.smaller ?_ a.2⟩,restrict_take (fun _ _ => trivial) hx⟩
  intro y hy
  by_cases h : A y
  · exact .inr ⟨hy.1,h⟩
  · exact .inl h

theorem width (M : Rank α) (A : Mask α) (xs : List α) (full : ∀ x, x ∈ xs) :
    let B : Mask α := fun x => ¬ A x
    tally (fun x t => upper M A x t ∧ ¬lower M A x t) xs + M.r allItems = M.r A + M.r B := by
  let B : Mask α := fun x => ¬ A x
  have lo := total M B A xs
  have hi := greedy_rank M A xs
  have u : pool B A xs = allItems := by funext x; simp [pool,B,seen,full,allItems,Classical.or_iff_not_imp_left]
  have v : seen A xs = A := by funext x; simp [seen,full]
  rw [u] at lo
  rw [v] at hi
  have ident (ys : List α) :
      tally (fun x t => upper M A x t ∧ ¬lower M A x t) ys + tally (lower M A) ys =
        tally (upper M A) ys := by
    induction ys with
    | nil => rfl
    | cons x t ih =>
      have h : lower M A x t → upper M A x t := fun p =>
        let s := sandwich M A x t p.1
        s.2 (s.1 p)
      simp only [tally]
      by_cases a : lower M A x t
      · simp [a,h a]; omega
      · by_cases b : upper M A x t <;> simp [a,b] <;> omega
  have h := ident xs
  change M.r B + tally (lower M A) xs = M.r allItems at lo
  change tally (upper M A) xs = M.r A at hi
  change _ + M.r allItems = M.r A + M.r B
  omega

end
end LinearMatroid.LocalOrder

namespace LinearMatroid.LocalOrder
open Classical
noncomputable section
variable {α : Type}

/-- If a greedy subsequence contains another and has no more jumps,
their decisions agree at every position. -/
private theorem exact_at {P Q : α → List α → Prop} {xs : List α}
    (sub : ∀ x t, (∃ a, xs = a ++ x::t) → P x t → Q x t)
    (le : tally Q xs ≤ tally P xs) :
    ∀ x t, (∃ a, xs = a ++ x::t) → (P x t ↔ Q x t) := by
  have bound (ys : List α)
      (h : ∀ x t, (∃ a, ys = a ++ x::t) → P x t → Q x t) :
      tally P ys ≤ tally Q ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have r := ih (fun y u ⟨a,e⟩ => h y u ⟨x::a,by simp [e]⟩)
      have p := h x t ⟨[],rfl⟩
      rw [tally,tally]
      grind
  induction xs with
  | nil => simp
  | cons x t ih =>
    have tail : ∀ y u, (∃ a, t = a ++ y::u) → P y u → Q y u :=
      fun y u ⟨a,e⟩ => sub y u ⟨x::a,by simp [e]⟩
    have r := bound t tail
    have p := sub x t ⟨[],rfl⟩
    rw [tally,tally] at le
    rintro y u ⟨_|⟨z,a⟩,e⟩
    · simp only [List.nil_append,List.cons.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      grind
    · exact ih tail (by grind) y u
        ⟨a,(List.cons.inj e).2⟩

/-- F is forced and A contains all global winners. For every live x,
contracting F and restricting to A reproduces its global decision. -/
theorem residual (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (F A : Mask α) (safe : ∀ x t, (∃ a, xs = a ++ x::t) →
      (F x → takeItem M allItems x t) ∧ (takeItem M allItems x t → A x)) :
    ∀ x t, (∃ a, xs = a ++ x::t) → ¬F x →
      (takeItem M allItems x t ↔ pick M F (fun y => A y ∧ ¬F y) x t) := by
  let G := takeItem M allItems
  let H := pick M F (fun y => ¬ F y)
  have hi : ∀ x t, (∃ a, xs = a ++ x::t) → G x t → takeItem M A x t :=
    fun x t e h => (sandwich M A x t ((safe x t e).2 h)).2 h
  have all : seen allItems xs = allItems := by funext x; simp [seen,allItems,full]
  have same : ∀ x t, (∃ a, xs = a ++ x::t) → (G x t ↔ takeItem M A x t) := by
    apply exact_at hi
    unfold G
    rw [greedy_rank,greedy_rank]
    have m := total M (seen A xs) allItems xs
    have z : pool (seen A xs) allItems xs = seen allItems xs := by
      funext x; simp [pool,seen,full,allItems]
    rw [z] at m
    omega
  have hf : ∀ x t, (∃ a, xs = a ++ x::t) → (F x ∨ H x t) → G x t := by
    intro x t e h
    rcases h with a|a
    · exact (safe x t e).1 a
    · refine ⟨trivial,Rank.smaller ?_ a.2⟩
      intro y hy
      by_cases p : F y
      · exact .inl p
      · exact .inr ⟨hy.1,p⟩
  have agree : ∀ x t, (∃ a, xs = a ++ x::t) → (F x ∨ H x t ↔ G x t) := by
    apply exact_at hf
    have l := total M F (fun y => ¬F y) xs
    have z : pool F (fun y => ¬F y) xs = allItems := by
      funext x; simp [pool,seen,full,allItems]; exact Classical.em _
    rw [z] at l
    have f := greedy_rank M F xs
    rw [show seen F xs = F by funext x; simp [seen,full]] at f
    have b (ys : List α) : tally (takeItem M F) ys + tally H ys ≤
        tally (fun x t => F x ∨ H x t) ys := by
      induction ys with
      | nil => exact Nat.le_refl _
      | cons x t ih =>
        have a : takeItem M F x t → F x := And.left
        have c : H x t → ¬ F x := And.left
        simp only [tally]
        grind
    have q := b xs
    change M.r F + tally H xs = M.r allItems at l
    unfold G
    rw [greedy_rank,all]; omega
  intro x t pos free
  constructor
  · intro h
    have low := ((agree x t pos).mpr h).resolve_left free
    exact ⟨⟨(safe x t pos).2 h,free⟩,Rank.smaller (by
      intro y hy; exact hy.imp_right (fun z => ⟨z.1,z.2.2⟩)) low.2⟩
  · intro h
    refine (same x t pos).mpr ⟨h.1.1,Rank.smaller ?_ h.2⟩
    intro y hy
    by_cases a : F y
    · exact .inl a
    · exact .inr ⟨hy.1,hy.2,a⟩

end
end LinearMatroid.LocalOrder
