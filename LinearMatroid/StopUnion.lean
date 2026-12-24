import LinearMatroid.BranchBarrier

/-! A common exceptional region for all projection trees. -/
namespace LinearMatroid.StopUnion
open Classical BranchBarrier
noncomputable section
variable {α : Type}

def leftCount (E : List α) (L T : Mask α) :=
  sizeOfMask (fun x => L x ∧ T x) E

theorem subadd (E : List α) (L S T : Mask α) :
    leftCount E L (fun x => S x ∨ T x) ≤ leftCount E L S + leftCount E L T := by
  induction E with
  | nil => simp [leftCount,sizeOfMask,tally]
  | cons x xs ih =>
    unfold leftCount sizeOfMask at *
    simp only [tally] at *
    by_cases a : L x <;> by_cases b : S x <;> by_cases c : T x <;>
      simp [a,b,c] <;> omega

def avoids (P T : Mask α) := ∀ x, T x → ¬ P x

variable (E : List α) (L : Mask α) (C : α → Mask α) (P : Mask α) (k : Nat)
def small (T : Mask α) :=
  stopping L C T ∧ avoids P T ∧ leftCount E L T < k

def gap := ∀ T, stopping L C T → avoids P T → leftCount E L T < 2*k →
    leftCount E L T < k

theorem merge (h : gap E L C P k) {S T : Mask α}
    (s : small E L C P k S) (t : small E L C P k T) :
    small E L C P k (fun x => S x ∨ T x) := by
  have st : stopping L C (fun x => S x ∨ T x) := by
    intro y hy x hx e
    rcases e with a | b
    · obtain ⟨z,c,m,n⟩ := s.1 y hy x hx a
      exact ⟨z,c,.inl m,n⟩
    · obtain ⟨z,c,m,n⟩ := t.1 y hy x hx b
      exact ⟨z,c,.inr m,n⟩
  have av : avoids P (fun x => S x ∨ T x) :=
    fun x a => a.elim (s.2.1 x) (t.2.1 x)
  have := subadd E L S T
  have := s.2.2
  have := t.2.2
  exact ⟨st,av,h _ st av (by omega)⟩

theorem common (pos : 0 < k) (h : gap E L C P k) (xs : List α) :
    ∃ Z, small E L C P k Z ∧
      ∀ x ∈ xs, ∀ T, small E L C P k T → T x → Z x := by
  induction xs with
  | nil =>
    have z : leftCount E L (fun _ => False) = 0 := by
      clear h
      induction E with
      | nil => rfl
      | cons x xs ih => simpa [leftCount,sizeOfMask,tally] using ih
    exact ⟨fun _ => False,⟨fun _ _ _ _ e => e.elim,fun _ e => e.elim,by omega⟩,
      by simp⟩
  | cons x xs ih =>
    obtain ⟨Z,z,cover⟩ := ih
    by_cases b : ∃ T, small E L C P k T ∧ T x
    · obtain ⟨T,t,m⟩ := b
      refine ⟨_,merge E L C P k h z t,?_⟩
      intro y hy U u a
      rcases List.mem_cons.mp hy with rfl | r
      · exact .inr m
      · exact .inl (cover y r U u a)
    · refine ⟨Z,z,?_⟩
      intro y hy U u a
      rcases List.mem_cons.mp hy with rfl | r
      · exact (b ⟨U,u,a⟩).elim
      · exact cover y r U u a

/-- Every block flat missing a nonexceptional label has large complement
once the prefix hits the private neighbours at all intermediate sizes. -/
theorem escape (f : fundamental L C) (pos : 0 < k) {w : Nat} (wide : 2*k ≤ w)
    (hits : ∀ T, k ≤ leftCount E L T → leftCount E L T ≤ w →
      ∃ y, P y ∧ privateTo L C T y) :
    ∃ Z, small E L C P k Z ∧ ∀ t : Tree α, checks L C t →
      ∀ H, (∀ x ∈ labels t, ¬ H x → rank t H < rank t (add x H)) →
      (∀ x ∈ labels t, P x → H x) →
      ∀ x ∈ E, x ∈ labels t → ¬ H x → ¬ Z x →
        w < leftCount E L (fun y => y ∈ labels t ∧ ¬ H y) := by
  have g : ∀ T, stopping L C T → avoids P T → leftCount E L T ≤ w →
      leftCount E L T < k := by
    intro T s av a
    apply Nat.lt_of_not_ge
    intro b
    obtain ⟨y,p,m⟩ := hits T b a
    exact av y (privateInside L C f s m) p
  obtain ⟨Z,z,cover⟩ := common E L C P k pos (fun T s a b => g T s a (by omega)) E
  refine ⟨Z,z,?_⟩
  intro t c H close incl x m b hx out
  have s := flat L C t c H close
  have a : avoids P (fun y => y ∈ labels t ∧ ¬ H y) :=
    fun y v p => v.2 (incl y v.1 p)
  exact Nat.lt_of_not_ge fun bad => out (cover x m _ ⟨s,a,g _ s a bad⟩ ⟨b,hx⟩)

end
end LinearMatroid.StopUnion
