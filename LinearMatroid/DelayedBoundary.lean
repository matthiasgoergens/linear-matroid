import LinearMatroid.LaminarScreen

/-! Outside elements omitted from D may arrive only after a protected
part C of A. Lists are expensive first. -/
namespace LinearMatroid.DelayedBoundary
open Classical LocalOrder Freeze
noncomputable section
variable {α : Type}

def early (A D : Mask α) (t : List α) := ∀ y, y ∈ t → A y ∨ D y

def forced (M : Rank α) (A D : Mask α) (x : α) (t : List α) :=
  early A D t ∧ pick M D A x t

/-- Both decisions persist when moving to a larger region. -/
theorem persist (M : Rank α) {A D B F : Mask α} (inc : Sub A B)
    (outside : Sub F D) (cover : Sub (join A D) (join B F))
    (x : α) (t : List α) (hx : A x) :
    (forced M A D x t → forced M B F x t) ∧
    (takeItem M B x t → takeItem M A x t) := by
  refine ⟨?_, restrict_take inc hx⟩
  intro h
  refine ⟨fun y hy => cover y (h.1 y hy), inc x hx, Rank.smaller ?_ h.2.2⟩
  rintro y (fy|⟨mem,_⟩)
  · exact .inl (outside y fy)
  exact (h.1 y mem).elim (fun a => .inr ⟨mem,a⟩) Or.inl

theorem sandwich (M : Rank α) (A D : Mask α) (x : α) (t : List α) (hx : A x) :
    (forced M A D x t → takeItem M allItems x t) ∧
    (takeItem M allItems x t → takeItem M A x t) := by
  refine ⟨?_, restrict_take (fun _ _ => trivial) hx⟩
  intro h
  refine ⟨trivial, Rank.smaller ?_ h.2.2⟩
  intro y hy
  exact (h.1 y hy.1).elim (fun a => .inr ⟨hy.1,a⟩) Or.inl

/-- The early scan already spans the protected part over D. -/
theorem span (M : Rank α) (A D C : Mask α) (sub : Sub C A) (xs : List α)
    (safe : ∀ x t, (∃ a, xs = a ++ x::t) → C x → early A D t) :
    M.r (join D (seen C xs)) ≤ M.r D + tally (forced M A D) xs := by
  induction xs with
  | nil =>
    rw [show join D (seen C []) = D by funext y; simp [join,seen]]
    simp [tally]
  | cons x t ih =>
    by_cases h : early A D t
    · have eq : tally (forced M A D) (x::t) = tally (pick M D A) (x::t) := by
        have aux (ys : List α) (ok : ∀ z u, (∃ a, ys = a ++ z::u) → early A D u) :
            tally (forced M A D) ys = tally (pick M D A) ys := by
          induction ys with
          | nil => rfl
          | cons z u ind =>
            rw [tally,tally,ind (by
              rintro w v ⟨a,e⟩; exact ok w v ⟨z::a,by simp [e]⟩)]
            simp [forced,ok z u ⟨[],rfl⟩]
        apply aux
        rintro z u ⟨a,e⟩ y mem
        cases a with
        | nil => simp at e; exact h y (by rw [e.2]; exact mem)
        | cons w b => simp at e; exact h y (by rw [e.2]; simp [mem])
      rw [eq,total]
      have mono := marginal M (A := D) (B := join D (seen C (x::t)))
        (fun _ p => Or.inl p) A (x::t)
      have b := total M (join D (seen C (x::t))) A (x::t)
      have eqp : pool (join D (seen C (x::t))) A (x::t) = pool D A (x::t) := by
        funext y; simp only [pool,join,seen]; grind [Sub]
      rw [eqp] at b
      omega
    · have no : ¬ C x := fun c => h (safe x t ⟨[],rfl⟩ c)
      have eq : seen C (x::t) = seen C t := by funext y; simp [seen]; grind
      specialize ih (by rintro z u ⟨a,e⟩; exact safe z u ⟨x::a,by simp [e]⟩)
      rw [eq,tally]; omega

theorem width (M : Rank α) (A D C : Mask α) (sub : Sub C A) (xs : List α)
    (full : ∀ x, x ∈ xs)
    (safe : ∀ x t, (∃ a, xs = a ++ x::t) → C x → early A D t) :
    tally (fun x t => takeItem M A x t ∧ ¬forced M A D x t) xs +
      M.r (join D C) ≤ M.r A + M.r D := by
  have f := span M A D C sub xs safe
  rw [show seen C xs = C by funext y; simp [seen,full]] at f
  have b := greedy_rank M A xs
  rw [show seen A xs = A by funext y; simp [seen,full]] at b
  have eq (ys : List α) :
      tally (fun x t => takeItem M A x t ∧ ¬forced M A D x t) ys +
      tally (forced M A D) ys = tally (takeItem M A) ys := by
    induction ys with
    | nil => rfl
    | cons x t ih =>
      have imp (h : forced M A D x t) : takeItem M A x t :=
        ⟨h.2.1, Rank.smaller (fun _ p => Or.inr p) h.2.2⟩
      simp only [tally]; grind
  specialize eq xs
  omega

/-- Inherited winners can be contracted even if the new outside set
has no relation to the ones used to certify them. -/
theorem independentCuts (M : Rank α) (A D C F : Mask α) (sub : Sub C A)
    (xs : List α) (full : ∀ x, x ∈ xs)
    (safe : ∀ x t, (∃ a, xs = a ++ x::t) → C x → early A D t)
    (won : ∀ x t, (∃ a, xs = a ++ x::t) → F x → takeItem M A x t) :
    tally (fun x t => takeItem M A x t ∧ ¬F x ∧ ¬forced M A (join D F) x t) xs +
      M.r (join D C) ≤ M.r A + M.r D := by
  have w := width M A (join D F) C sub xs full (by
    intro x t e c y hy
    exact (safe x t e c y hy).imp_right Or.inl)
  have mono := LaminarScreen.rankMono M xs full
    (U := join D C) (V := join (join D F) C) (by unfold Sub join; grind)
  have cost := total M D F xs
  rw [show pool D F xs = join D F by funext y; simp [pool,seen,full,join]] at cost
  have count (ys : List α) (tail : ∃ a, xs = a ++ ys) :
      tally (fun x t => takeItem M A x t ∧ ¬F x ∧ ¬forced M A (join D F) x t) ys +
      tally (pick M D F) ys ≤
      tally (fun x t => takeItem M A x t ∧ ¬forced M A (join D F) x t) ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      obtain ⟨a,e⟩ := tail
      specialize ih ⟨a ++ [x],by simp [e]⟩
      have inc := won x t ⟨a,e⟩
      have fin : pick M D F x t → F x := And.left
      have excl (f : F x) : ¬forced M A (join D F) x t := by
        intro h
        have p : pool (join D F) A t x := .inl (.inr f)
        have eq : add x (pool (join D F) A t) = pool (join D F) A t := by
          funext y; simp only [add]; grind
        have lt := h.2.2
        rw [eq] at lt
        exact Nat.lt_irrefl _ lt
      simp only [tally]; grind
  specialize count xs ⟨[],rfl⟩
  omega

/-- Only the live list L needs scanning. F and the discarded labels in
A can have completely unknown internal orders. -/
def report (M : Rank α) (A D F L : Mask α) (x : α) (t : List α) :=
  early A D t ∧ pick M (join D F) L x t

theorem simulate (M : Rank α) (A D F L : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) (inside : Sub F A) (live : Sub L A)
    (apart : ∀ x, L x → ¬F x)
    (correct : ∀ x t, (∃ a, xs = a ++ x::t) →
      (F x → takeItem M allItems x t) ∧
      (takeItem M allItems x t → A x → ¬F x → L x))
    (x : α) (t : List α) (pos : ∃ a, xs = a ++ x::t) :
    (forced M A (join D F) x t → report M A D F L x t) ∧
    (report M A D F L x t → takeItem M allItems x t) := by
  let U : Mask α := fun y => ¬A y ∨ F y ∨ L y
  have res := residual M xs full F U (by
    intro y u p
    refine ⟨(correct y u p).1, fun h => ?_⟩
    have := (correct y u p).2 h
    unfold U; grind)
  have sound (h : report M A D F L x t) : takeItem M allItems x t := by
    have nf := apart x h.2.1
    refine (res x t pos nf).mpr ⟨⟨.inr (.inr h.2.1),nf⟩,Rank.smaller ?_ h.2.2⟩
    rintro y (f|⟨mem,u,ny⟩)
    · exact .inl (.inr f)
    have := h.1 y mem
    simp only [pool,join,seen,U] at *
    grind
  refine ⟨?_,sound⟩
  intro h
  have e : early A D t := by
    intro y mem
    have := h.1 y mem
    unfold join at this
    grind [Sub]
  have nf : ¬F x := by
    intro f
    have p : pool (join D F) A t x := .inl (.inr f)
    have eq : add x (pool (join D F) A t) = pool (join D F) A t := by
      funext y; simp only [add]; grind
    have lt := h.2.2
    rw [eq] at lt
    exact Nat.lt_irrefl _ lt
  have win := (sandwich M A (join D F) x t h.2.1).1 h
  refine ⟨e,(correct x t pos).2 win h.2.1 nf,Rank.smaller ?_ h.2.2⟩
  exact fun y p => p.imp_right (fun m => ⟨m.1,live y m.2⟩)

theorem both {n a b c d w l u : Nat} (partition : w + l + u = n)
    (primal : a ≤ b + w) (dual : c ≤ d + l) :
    u + a + c ≤ n + b + d := by omega
end
end LinearMatroid.DelayedBoundary
