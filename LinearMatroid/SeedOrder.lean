import LinearMatroid.LocalList

/-! An order with few paid positions exists iff small seed sets
hit every obstruction. As elsewhere the cheaper items are the tail. -/
namespace LinearMatroid.SeedOrder
open Classical LocalOrder
noncomputable section
variable {α : Type}

def members (xs : List α) : Mask α := fun x => x ∈ xs
abbrev Test (α : Type) := α → Mask α → Prop

def decreases (T : Test α) := ∀ x U V, Sub U V → T x V → T x U

def blocked (T : Test α) (A R : Mask α) :=
  (∃ x, R x) ∧ Sub R A ∧ ∀ x, R x → T x (fun y => A y ∧ ¬ R y)

def hits (T : Test α) (A S : Mask α) :=
  ∀ R, blocked T A R → ∃ x, R x ∧ S x

def respects (T : Test α) (S : Mask α) : List α → Prop
  | [] => True
  | x::xs => respects T S xs ∧ (T x (members xs) → S x)

theorem necessary (T : Test α) (dec : decreases T) (S : Mask α)
    (xs : List α) (ok : respects T S xs) : hits T (members xs) S := by
  intro R h
  obtain ⟨⟨x,hx⟩,incl,forced⟩ := h
  have touch : ∃ z ∈ xs, R z := ⟨x,incl x hx,hx⟩
  generalize eq : members xs = A at forced
  have sub : Sub (members xs) A := by rw [eq]; exact fun _ h => h
  clear eq incl
  induction xs with
  | nil => simp at touch
  | cons y t ih =>
    rw [respects] at ok
    by_cases seen : ∃ z ∈ t, R z
    · exact ih ok.1 seen (fun z hz => sub z (List.mem_cons_of_mem _ hz))
    have hy : R y := by simp at touch; grind
    refine ⟨y,hy,ok.2 (dec _ _ _ ?_ (forced y hy))⟩
    intro z hz
    exact ⟨sub z (List.mem_cons_of_mem _ hz),fun r => seen ⟨z,hz,r⟩⟩

theorem extend (T : Test α) (S A : Mask α) (hit : hits T A S)
    (left done : List α) (cover : ∀ x, A x ↔ x ∈ left ∨ x ∈ done)
    (nd : (left ++ done).Nodup) (ok : respects T S done) :
    ∃ ys, ys.Perm (left ++ done) ∧ respects T S ys := by
  by_cases empty : left = []
  · subst left; exact ⟨done,by simp,ok⟩
  have step : ∃ x ∈ left, T x (members done) → S x := by
    apply Classical.byContradiction
    intro fail
    have disj := (List.nodup_append.mp nd).2.2
    have eq : (fun y => A y ∧ ¬ members left y) = members done := by
      funext y
      have h : y ∈ left → y ∈ done → False := fun hy hz => disj y hy y hz rfl
      simp [members,cover]; grind
    have block : blocked T A (members left) := by
      refine ⟨?_,fun x hx => (cover x).mpr (.inl hx),?_⟩
      · cases left with
        | nil => contradiction
        | cons a t => exact ⟨a,by simp [members]⟩
      · rw [eq]
        exact fun x hx => Classical.byContradiction (fun n =>
          fail ⟨x,hx,fun a => (n a).elim⟩)
    obtain ⟨x,hx,h⟩ := hit _ block
    exact fail ⟨x,hx,fun _ => h⟩
  obtain ⟨x,hx,pay⟩ := step
  obtain ⟨a,b,h⟩ := List.append_of_mem hx
  subst left
  have perm : ((a++b) ++ x::done).Perm ((a++x::b) ++ done) := by
    simp only [List.append_assoc,List.cons_append]
    exact (List.perm_middle (a:=x) (l₁:=b) (l₂:=done)).append_left a
  obtain ⟨ys,hp,good⟩ := extend T S A hit (a++b) (x::done)
    (by intro y; simp [cover]; grind) (perm.nodup_iff.mpr nd) ⟨ok,pay⟩
  exact ⟨ys,hp.trans perm,good⟩
termination_by left.length
decreasing_by simp_all

def error (M : Rank α) (B A : Mask α) : Test α := fun x L =>
  ¬ B x ∧ A x ∧ let U : Mask α := fun z => (B z ∧ ¬ A z) ∨ (L z ∧ A z)
                M.r U < M.r (add x U)

theorem monotone (M : Rank α) (B A : Mask α) : decreases (error M B A) := by
  intro x U V h p
  exact ⟨p.1,p.2.1,Rank.smaller (fun y hy =>
    hy.imp_right (fun u => ⟨h _ u.1,u.2⟩)) p.2.2⟩

theorem tally_eq (M : Rank α) (B A : Mask α) (xs : List α) :
    LocalList.penalty M B A xs = tally (fun x t => error M B A x (members t)) xs := by
  rfl

end
end LinearMatroid.SeedOrder
