import LinearMatroid.Swing

namespace LinearMatroid.Swing
open SwapComponents
variable {α : Type} (M : Rank α)

private theorem consAttach (x : α) (A : Mask α) (t : List α) :
    attach A (x::t) = add x (attach A t) := by
  funext y; simp [attach,add,or_left_comm]

/-- Scan the same list in two contexts. Keep the winners lost when
enlarging the context. They still win over any smaller context and
lose over any larger one containing all discarded items. -/
theorem extract {A B : Mask α} (ab : Sub A B) (t : List α) (nd : t.Nodup) :
    ∃ w : List α, w.Sublist t ∧
      M.r (attach A t) + M.r B = M.r (attach B t) + M.r A + w.length ∧
      (∀ D, Sub D A → M.r (attach D w) = M.r D + w.length) ∧
      (∀ D, Sub B D → (∀ y ∈ t, y ∉ w → D y) → M.r (attach D w) = M.r D) := by
  induction t with
  | nil =>
    have eq (D : Mask α) : attach D [] = D := by funext y; simp [attach]
    exact ⟨[],List.Sublist.refl _, by simp [eq,Nat.add_comm],by simp [eq],by simp [eq]⟩
  | cons x t ih =>
    obtain ⟨fresh,nt⟩ := List.nodup_cons.mp nd
    obtain ⟨w,sub,c,u,v⟩ := ih nt
    have a := M.step x (attach A t)
    have b := M.step x (attach B t)
    have d := M.diminish x (attach A t) (attach B t)
      (fun y h => h.imp_left (ab y))
    by_cases changeBit : M.r (attach A t) < M.r (add x (attach A t)) ∧
        M.r (add x (attach B t)) ≤ M.r (attach B t)
    · refine ⟨x::w,sub.cons_cons _,by rw [consAttach,consAttach,List.length_cons]; omega,?_,?_⟩
      · intro D h
        have g : M.r (attach D w) < M.r (add x (attach D w)) :=
          Rank.smaller (fun y l => l.imp (h y) (fun m => sub.subset m)) changeBit.1
        have := M.step x (attach D w)
        have := u D h
        rw [consAttach,List.length_cons]
        omega
      · intro D h keep
        have rest : ∀ y ∈ t, y ∉ w → D y := by
          intro y yt yw
          exact keep y (by simp [yt]) (by simp [yw,show y ≠ x from fun e => fresh (e ▸ yt)])
        have l : Sub (attach B t) (attach D w) := by
          rintro y (yb|yt)
          · exact Or.inl (h y yb)
          by_cases yw : y ∈ w
          · exact Or.inr yw
          exact Or.inl (rest y yt yw)
        have := M.diminish x _ _ l
        have := M.step x (attach D w)
        have := v D h rest
        rw [consAttach]
        omega
    · refine ⟨w,sub.cons _,by rw [consAttach,consAttach]; omega,u,?_⟩
      exact fun D h keep => v D h (fun y yt => keep y (by simp [yt]))

/-- Every ideal defect with an antichain on one side produces
a switchable subset of exactly that cardinality. -/
theorem defectWitness {p : α → α → Prop} {I J : Mask α}
    (i : ideal p I) (j : ideal p J) (t : List α) (nd : t.Nodup)
    (diff : ∀ x, x ∈ t ↔ I x ∧ ¬ J x)
    (anti : ∀ x y, x ∈ t → y ∈ t → ¬ p x y) :
    ∃ w : List α, w.Sublist t ∧
      M.r I + M.r J = M.r (fun x => I x ∨ J x) + M.r (fun x => I x ∧ J x) + w.length ∧
      (let T := fun x => x ∈ w
       M.r (attach (before p T) w) = M.r (before p T) + w.length ∧
       M.r (attach (late p T) w) = M.r (late p T)) := by
  let A : Mask α := fun x => I x ∧ J x
  obtain ⟨w,s,c,u,v⟩ := extract M (A := A) (B := J) (fun _ h => h.2) t nd
  have a : attach A t = I := by funext x; simp only [attach,A,diff]; by_cases h : J x <;> simp [h]
  have b : attach J t = fun x => I x ∨ J x := by funext x; simp only [attach,diff]; by_cases h : J x <;> simp [h]
  rw [a,b] at c
  refine ⟨w,s,c,u _ ?_,v _ ?_ ?_⟩
  · rintro x ⟨y,yw,xy⟩
    have yt := s.subset yw
    have xi := i x y xy ((diff y).mp yt).1
    exact ⟨xi,Classical.byContradiction fun nj =>
      anti x y ((diff x).mpr ⟨xi,nj⟩) yt xy⟩
  · intro x xj
    exact ⟨fun xw => ((diff x).mp (s.subset xw)).2 xj,
      fun y yw yx => ((diff y).mp (s.subset yw)).2 (j y x yx xj)⟩
  · exact fun x xt nw => ⟨nw,fun y yw => anti y x (s.subset yw) xt⟩

theorem realizeDefect {p : α → α → Prop} (tr : ∀ a b c, p a b → p b c → p a c)
    (w : List α) (anti : ∀ x y, x ∈ w → y ∈ w → ¬ p x y)
    (u : let T := fun x => x ∈ w
         M.r (attach (before p T) w) = M.r (before p T) + w.length ∧
         M.r (attach (late p T) w) = M.r (late p T)) :
    ∃ I J, ideal p I ∧ ideal p J ∧ (∀ x, x ∈ w ↔ I x ∧ ¬ J x) ∧
      M.r I + M.r J = M.r (fun x => I x ∨ J x) + M.r (fun x => I x ∧ J x) + w.length := by
  let T := fun x => x ∈ w
  let A := before p T
  let C := late p T
  obtain ⟨ac,i,j⟩ := contexts p (T := T) tr anti
  refine ⟨attach A w,C,i,j,?_,?_⟩
  · intro x
    exact ⟨fun h => ⟨Or.inr h,fun l => l.1 h⟩,
      fun ⟨h,g⟩ => h.resolve_left (fun a => g (ac x a))⟩
  · have un : (fun x => attach A w x ∨ C x) = attach C w := by
      funext x
      exact propext ⟨fun h => h.elim (fun l => l.imp_left (ac x)) Or.inl,
        fun h => h.elim Or.inr (fun m => Or.inl (Or.inr m))⟩
    have inter : (fun x => attach A w x ∧ C x) = A := by
      funext x
      exact propext ⟨fun h => h.1.resolve_right h.2.1,fun a => ⟨Or.inl a,ac x a⟩⟩
    rw [un,inter]
    change M.r (attach A w) = M.r A + w.length ∧ M.r (attach C w) = M.r C at u
    omega
end LinearMatroid.Swing
