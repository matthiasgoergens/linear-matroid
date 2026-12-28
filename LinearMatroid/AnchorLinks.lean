import LinearMatroid.LinkPeel

/-! A prefix of projected winners suffices for links among rows with
no earlier nominee. -/
namespace LinearMatroid.AnchorLinks
open Freeze LinkPeel RowStars HiddenFrame
variable {α : Type} {M : Rank α} {R P B J C : Mask α} {i z : α}

/-- Equal ranks on nested sets stay equal on adjoining the same set. -/
theorem transfer (xs : List α) (full : ∀ x, x ∈ xs)
    {A D : Mask α} (sub : Sub A D) (eq : M.r A = M.r D) (X : Mask α) :
    M.r (join A X) = M.r (join D X) := by
  have a := dr M xs full sub X
  have b := LocalOrder.total M (join A X) (join D X) xs
  have e : LocalOrder.pool (join A X) (join D X) xs = join D X := by
    funext y
    simp [LocalOrder.pool,seen,full,join]
    have := sub y
    grind
  rw [e] at b
  omega

/-- Each row in the list raises rank when added back separately to
the frozen rows and prefix. Independence over the other rows then
persists as we remove more rows. -/
theorem remove
    (sub : Sub C P) (eq : M.r (before B R C) = M.r (before B R P))
    (js : List α)
    (fresh : ∀ j ∈ js, B j ∧ ¬ R j ∧ linked M B P (add j R) j) :
    M.r (before B (fun y => R y ∨ y ∈ js) C) =
      M.r (before B (fun y => R y ∨ y ∈ js) P) := by
  induction js with
  | nil => simpa using eq
  | cons j js ih =>
    obtain ⟨bj,rj,f⟩ := fresh j (by simp)
    have tail := ih (fun x h => fresh x (by simp [h]))
    by_cases dup : j ∈ js
    · simpa only [show (fun y => R y ∨ y ∈ j::js) = (fun y => R y ∨ y ∈ js) by
        funext y; simp; grind] using tail
    let S : Mask α := fun y => R y ∨ y ∈ j::js
    have e (A : Mask α) : before B (fun y => R y ∨ y ∈ js) A =
        add j (before B S A) := by
      funext y
      simp [S,before,add]
      grind
    rw [e,e] at tail
    have u : M.r (before B S P) < M.r (add j (before B S P)) :=
      Rank.smaller (B := before B (add j R) P) (by
        intro y; simp [before,S,add]; grind) (Nat.lt_of_not_ge f)
    have v := Rank.smaller (A := before B S C) (fun y a => a.imp_right (sub y)) u
    have := M.step j (before B S C)
    have := M.step j (before B S P)
    change M.r (before B S C) = M.r (before B S P)
    omega

theorem reconstruct (xs : List α) (full : ∀ x, x ∈ xs)
    (sub : Sub C P) (eq : M.r (before B R C) = M.r (before B R P))
    (js : List α)
    (fresh : ∀ j ∈ js, B j ∧ ¬ R j ∧ linked M B P (add j R) j)
    (inside : Sub J (fun y => y ∈ js)) (z i : α) :
    linked M B (add z C) J i ↔ linked M B (add z P) J i := by
  let S : Mask α := fun y => R y ∨ y ∈ js
  have u := remove sub eq js fresh
  have a : Sub (before B S C) (before B S P) := fun y h => h.imp_right (sub y)
  let X : Mask α := fun y => y = z ∨ (B y ∧ ¬ J y)
  have e (A : Mask α) : before B J (add z A) = join (before B S A) X := by
    funext y
    have := inside y
    simp [join,before,S,X,add]; grind
  have g := transfer xs full a u X
  have h := transfer xs full a u (add i X)
  have t (A : Mask α) : add i (join A X) = join A (add i X) := by
    funext y; simp [add,join,or_left_comm]
  unfold linked Sp
  rw [e,e,t,t,g,h]

end LinearMatroid.AnchorLinks
