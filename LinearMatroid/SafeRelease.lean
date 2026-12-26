import LinearMatroid.PrefixRows

/-! Deleting marked labels while preserving a whole prefix flag. -/
namespace LinearMatroid.SafeRelease
open Freeze HiddenFrame Classical
variable {α β : Type}

def keep (A X : Mask α) : Mask α := fun i => A i ∧ ¬ X i

/-- At every prefix, removing the marked labels leaves the same
closure after contracting Z if every marked label disappears. -/
theorem spans (M : Rank α) (X Z : Mask α) (l : List α)
    (kill : ∀ x t, (∃ a, l = a ++ x::t) → X x →
      Sp M (join Z (PrefixRows.rows t)) x) :
    ∀ x, PrefixRows.rows l x → Sp M (join Z (keep (PrefixRows.rows l) X)) x := by
  induction l with
  | nil => simp [PrefixRows.rows]
  | cons y t ih =>
    have old := ih (fun x s h => by
      obtain ⟨a,e⟩ := h
      exact kill x s ⟨y::a,by simp [e]⟩)
    let U := join Z (keep (PrefixRows.rows (y::t)) X)
    have grow : Sub (join Z (keep (PrefixRows.rows t) X)) U := by
      simp only [Sub,U,join,keep,PrefixRows.rows,List.mem_cons]; grind
    have covered : ∀ x, PrefixRows.rows t x → Sp M U x :=
      fun x h => up (old x h) grow
    intro x h
    rcases List.mem_cons.mp h with rfl | ht
    · by_cases m : X x
      · have s := kill x t ⟨[],rfl⟩ m
        have aux (a : List α) (sub : ∀ z ∈ a, Sp M U z)
            (aSp : Sp M (join U (PrefixRows.rows a)) x) : Sp M U x := by
          induction a with
          | nil =>
            rwa [show join U (PrefixRows.rows []) = U by funext i; simp [join,PrefixRows.rows]] at aSp
          | cons b a recu =>
            rw [show join U (PrefixRows.rows (b::a)) = add b (join U (PrefixRows.rows a)) by
              funext i; simp [join,PrefixRows.rows,add,or_left_comm]] at aSp
            exact recu (fun z q => sub z (by simp [q]))
              (substSpan aSp (up (sub b (by simp)) (fun _ h => Or.inl h)))
        exact aux t covered (up s (fun i w => w.imp_left (fun h => Or.inl h)))
      · have mem : U x := Or.inr ⟨by simp [PrefixRows.rows],m⟩
        change Sp M U x
        unfold Sp
        rw [show add x U = U by funext z; unfold add; grind]
        exact Nat.le_refl _
    · exact covered _ ht

/-- If a release J is safe, then a maximal safe D reports every output
seen on J. Here C is a minimal release inside J for an absent output.
Only pairs of terms on opposite sides of the mask need be nested. -/
theorem complete (F : Mask α → Mask β) (X : Mask β)
    (term : β → Mask α → Prop)
    (witness : ∀ S x, F S x → ∃ C, term x C ∧ Sub C S)
    (suff : ∀ S x C, term x C → Sub C S → F S x)
    (lam : ∀ x y C A, ¬X x → X y → term x C → term y A → ∀ i, C i → A i → Sub C A ∨ Sub A C)
    (unit : ∀ S i x y, F (add i S) x → ¬F S x → F (add i S) y → ¬F S y → x = y)
    (J D : Mask α) (safe : ∀ y, F J y → ¬X y)
    (free : ∀ y, F D y → ¬X y)
    (maximal : ∀ i, ¬ D i → ∃ y, F (add i D) y ∧ X y) : Sub (F J) (F D) := by
  intro x hx
  apply Classical.byContradiction
  intro absent
  obtain ⟨C,t,cj⟩ := witness J x hx
  have e : ∃ i, C i ∧ ¬D i := by
    apply Classical.byContradiction
    intro h
    exact absent (suff D x C t (fun i hi => Classical.byContradiction (fun n => h ⟨i,hi,n⟩)))
  obtain ⟨i,ci,di⟩ := e
  obtain ⟨y,fy,bad⟩ := maximal i di
  have ny : ¬F D y := fun h => free y h bad
  obtain ⟨A,u,a⟩ := witness _ _ fy
  have ai : A i := by
    apply Classical.byContradiction
    intro n
    exact ny (suff D y A u (fun j hj => (a j hj).elim
      (fun eq => False.elim (n (eq ▸ hj))) id))
  rcases lam _ _ _ _ (safe x hx) bad t u i ci ai with ca|ac
  · have eq := unit D i x y (suff _ _ _ t (fun j h => a j (ca j h))) absent fy ny
    exact safe x hx (eq.symm ▸ bad)
  · exact safe y (suff _ _ _ u (fun j h => cj j (ac j h))) bad
end LinearMatroid.SafeRelease
