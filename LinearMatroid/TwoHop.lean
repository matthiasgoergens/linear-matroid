import LinearMatroid.DotLayers

/-! The extra exchanges created by changing contractions have endpoints
within two directed steps of a common set of exceptional coordinates. -/
namespace LinearMatroid.TwoHop
open Classical Freeze HiddenHierarchy LocalOrder DotLayers
noncomputable section
variable {α : Type} (M : Rank α) (xs : List α) (full : ∀ a, a ∈ xs)
include xs full

theorem absorb (T D : Mask α) (h : ∀ z, D z → M.r (add z T) ≤ M.r T) :
    M.r (join T D) = M.r T := by
  have zero (l : List α) : tally (pick M T D) l = 0 := by
    induction l with
    | nil => rfl
    | cons x t ih =>
      have no : ¬pick M T D x t := fun hx =>
        Nat.not_lt_of_ge (h x hx.1) (Rank.smaller (fun _ => Or.inl) hx.2)
      simp [tally,no,ih]
  have a := total M T D xs
  rw [show pool T D xs = join T D by funext x; simp [pool,seen,full,join], zero] at a
  exact a.symm

/-- Keep greedy winners over I ∪ J. The list of dropped coordinates
pays exactly for the loss of marginal rank of J. -/
theorem roots (I J : Mask α) (l : List α)
    (basis : M.r (pool I allItems l) = M.r I + l.length) :
    ∃ (T : Mask α) (Z : List α),
      (∀ x ∈ l, ¬T x → x ∈ Z) ∧ (∀ x ∈ Z, x ∈ l) ∧
      gap M J (join I T) = gap M J I ∧
      Z.length + gap M J (pool I allItems l) = gap M J I := by
  let W := join I J
  have split (u : List α) :
      ∃ (T : Mask α) (Z : List α),
        (∀ x ∈ u, ¬T x → x ∈ Z) ∧ (∀ x ∈ Z, x ∈ u) ∧ (∀ x, T x → x ∈ u) ∧
        M.r (join W T) = M.r (pool W allItems u) ∧
        M.r (join I T) + Z.length ≤ M.r I + u.length ∧
        M.r (join W T) + Z.length = M.r W + u.length := by
    induction u with
    | nil =>
      refine ⟨fun _ => False, [], ?_⟩
      unfold join pool seen; simp
    | cons x t ih =>
      obtain ⟨T,Z,hz,sub,st,eq,small,bill⟩ := ih
      have push (C : Mask α) : join C (add x T) = add x (join C T) := by
        funext a; simp only [join,add]; grind
      have eq' : pool W allItems (x::t) = add x (pool W allItems t) := by
        funext a; simp [pool,seen,allItems,add]; grind
      by_cases h : M.r (pool W allItems t) < M.r (pool W allItems (x::t))
      · refine ⟨add x T,Z,?_,fun z m => List.mem_cons_of_mem x (sub z m),?_,?_⟩
        · intro z mem no
          exact hz z ((List.mem_cons.mp mem).resolve_left (fun e => no (.inl e)))
            (fun a => no (.inr a))
        · intro z a; exact List.mem_cons.mpr (a.imp_right (st z))
        rw [push,push,List.length_cons,eq']
        rw [eq'] at h
        have incl : Sub (join W T) (pool W allItems t) := by
          -- A chosen mask can be restricted to the processed list.
          intro z a
          exact a.elim Or.inl (fun b => Or.inr ⟨st z b,trivial⟩)
        have inc := Rank.smaller incl h
        have := M.step x (join I T)
        have := M.step x (join W T)
        have := M.step x (pool W allItems t)
        omega
      · refine ⟨T,x::Z,?_,?_,fun z a => List.mem_cons_of_mem x (st z a),?_⟩
        · intro z mem no
          exact List.mem_cons.mpr ((List.mem_cons.mp mem).imp_right (fun a => hz z a no))
        · intro z mem
          exact List.mem_cons.mpr ((List.mem_cons.mp mem).imp_right (sub z))
        simp only [List.length_cons]
        rw [eq'] at h ⊢
        have := M.step x (pool W allItems t)
        omega
  obtain ⟨T,Z,hz,sub,_,eq,small,bill⟩ := split l
  refine ⟨T,Z,hz,sub,?_,?_⟩
  · have := anti (M := M) xs full J (show Sub I (join I T) from fun _ => Or.inl)
    unfold gap at *
    rw [show join (join I T) J = join W T by funext z; simp [join,W,or_right_comm]] at *
    change M.r (join W T) - M.r (join I T) = M.r W - M.r I
    have := mono M xs full (show Sub I W from fun _ => Or.inl)
    unfold W at *
    omega
  · unfold gap
    rw [show join (pool I allItems l) J = pool W allItems l by
      funext z; simp [join,pool,W,or_right_comm]]
    have := mono M xs full (show Sub (pool I allItems l) (pool W allItems l) from
      fun _ a => a.imp_left Or.inl)
    unfold W at *
    omega

/-- T is the retained subset of the reference coordinates X. D is
the other basis support at x. The contraction I is fixed throughout. -/
theorem locate (I J X T D : Mask α) (N : α → Mask α) (x : α)
    (clean : gap M J (join I T) = gap M J I)
    (hx : X x) (ins : ∀ y, D y → Sub (N y) X)
    (span : ∀ y, D y → M.r (add y (join I (N y))) ≤ M.r (join I (N y)))
    (old : M.r (add x (join D J)) ≤ M.r (join D J))
    (new : M.r (join I D) < M.r (add x (join I D))) :
    ∃ z, X z ∧ ¬T z ∧ (z = x ∨ ∃ y, D y ∧ N y z) := by
  apply Classical.byContradiction
  intro no
  have covered (z) (hz : add x (join I D) z) :
      M.r (add z (join I T)) ≤ M.r (join I T) := by
    have self (a : join I T z) : M.r (add z (join I T)) ≤ M.r (join I T) :=
      mono M xs full (fun _ h => h.elim (fun e => e ▸ a) id)
    rcases hz with rfl|hi|hd
    · exact self (.inr (Classical.byContradiction fun n => no ⟨_,hx,n,.inl rfl⟩))
    · exact self (.inl hi)
    · apply Nat.le_of_not_gt
      intro h
      apply Nat.not_lt_of_ge (span z hd)
      apply Rank.smaller _ h
      intro w hw
      exact hw.imp_right fun m => Classical.byContradiction fun n =>
        no ⟨w,ins z hd w m,n,.inr ⟨z,hd,m⟩⟩
  have flat := absorb M xs full (join I T) (add x (join I D)) covered
  have up := mono M xs full (show Sub (join (join I T) J)
      (join (join (join I T) (add x (join I D))) J) from fun _ h => h.imp_left Or.inl)
  have e := anti (M := M) xs full J (show Sub I (join I D) from fun _ => Or.inl)
  have f := anti (M := M) xs full J (show Sub (join I D) (add x (join I D)) from fun _ => Or.inr)
  have g := anti (M := M) xs full J
    (show Sub (add x (join I D)) (join (join I T) (add x (join I D))) from fun _ => Or.inr)
  have eq : gap M J (join I D) = gap M J (add x (join I D)) := by
    unfold gap at *
    omega
  have blocked := M.diminish x (join D J) (join (join I D) J) (fun _ h => h.imp_left Or.inr)
  have increase := transfer (M := M) xs full J (join I D) (join I D) (join (join I D) J) x
    (fun _ => id) (fun _ => Or.inl) (fun _ => Or.inl) (fun _ => id) eq new
  omega

/-- One simultaneous list works for every failed spanning test.
The rank of J over the full reference basis is zero. -/
theorem neighborhoods (I J : Mask α) (l : List α) (D N : α → Mask α)
    (basis : M.r (pool I allItems l) = M.r I + l.length)
    (complete : M.r (join (pool I allItems l) J) = M.r (pool I allItems l))
    (ins : ∀ x ∈ l, ∀ y, D x y → ∀ z, N y z → z ∈ l)
    (span : ∀ x ∈ l, ∀ y, D x y →
      M.r (add y (join I (N y))) ≤ M.r (join I (N y)))
    (old : ∀ x ∈ l, M.r (add x (join (D x) J)) ≤ M.r (join (D x) J)) :
    ∃ Z : List α, Z.length = gap M J I ∧ (∀ z ∈ Z, z ∈ l) ∧
      ∀ x ∈ l, M.r (join I (D x)) < M.r (add x (join I (D x))) →
        x ∈ Z ∨ ∃ z ∈ Z, ∃ y, D x y ∧ N y z := by
  obtain ⟨T,Z,drop,sub,clean,bill⟩ := roots M xs full I J l basis
  have zero : gap M J (pool I allItems l) = 0 := by simp [gap,complete]
  refine ⟨Z,by omega,sub,?_⟩
  intro x hx new
  obtain ⟨z,hz,nt,rfl|path⟩ := locate M xs full I J (fun z => z ∈ l) T
    (D x) N x clean hx (ins x hx) (span x hx) (old x hx) new
  · exact .inl (drop _ hz nt)
  · exact .inr ⟨z,drop z hz nt,path⟩

end
end LinearMatroid.TwoHop
