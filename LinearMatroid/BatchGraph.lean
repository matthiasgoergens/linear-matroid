import LinearMatroid.BatchDistance

/-! Characterise independent batches by a single directed graph. -/
namespace LinearMatroid.BatchGraph
open ChainRange RangeUnion AnchorRounds BatchDistance Classical
noncomputable section
variable {α : Type} {p r s : Rel α} {a b : α → Nat} {n : Nat}

def graph (p r s : Rel α) : Rel α :=
  fun x z => p x z ∨ r x z ∨ ∃ y, p x y ∧ s y z

structure Batch (p r s : Rel α) (a b : α → Nat) : Prop where
  old : ordered r a
  new : ordered s b
  le : ∀ x, b x ≤ a x
  legal : ∀ S, Ext p (earlier (mix a b S))

theorem necessary (h : Batch p r s a b) : ordered (graph p r s) a := by
  have cross (x y) (e : p x y) : a x < b y := by
    have ne : x ≠ y := by
      intro eq; subst y
      have w := h.legal (fun _ => True)
      exact w.irr x (w.keep e)
    have u := (h.legal (fun i => i = y)).keep e
    simpa [earlier,mix,ne] using u
  intro x z g
  rcases g with e|e|⟨y,e,t⟩
  · exact Nat.lt_of_lt_of_le (cross x z e) (h.le z)
  · exact h.old x z e
  · exact Nat.lt_of_lt_of_le (Nat.lt_trans (cross x y e) (h.new y z t)) (h.le z)

theorem blocked (h : Batch p r s a b) {x y z : α}
    (xy : r x y) (yz : p y z) (zx : s z x) : False :=
  Nat.lt_irrefl _ (Nat.lt_trans (h.old x y xy) (necessary h y x (.inr (.inr ⟨z,yz,zx⟩))))

theorem sufficient {xs : List α} (full : ∀ x, x ∈ xs)
    (A : Input (graph p r s) n a) (C : Mask α)
    (side : ∀ x y, s x y → C x ∧ ¬C y) :
    ∃ u v, earlier u = earlier a ∧ Batch p r s u v := by
  let old := fun x => a x + 1
  let gap := fun x => push p (fun _ => 0) old x xs
  let target := fun x => if C x then gap x else old x
  have before (x y) (h : p x y) : old x ≤ gap y :=
    (spec p (fun _ => 0) old y xs).2.1 x (full x) h
  have lt (x) : gap x < old x := by
    rcases (spec p (fun _ => 0) old x xs).2.2 with e|⟨z,h,e⟩
    · change gap x = 0 at e; unfold old at *; omega
    · change gap x = old z at e
      rw [e]; exact Nat.succ_lt_succ (A.ord z x (.inl h))
  let u := key n a old
  let v := key n a target
  have mono (x) : v x ≤ u x := by
    have h : target x ≤ old x := by have := lt x; unfold target; split <;> omega
    exact Nat.add_le_add_right (Nat.mul_le_mul_right n h) _
  have same : earlier u = earlier a := by
    funext x y; apply propext
    have f (i j) (r : a i < a j) : u i < u j := lex (Nat.succ_lt_succ r) (A.lim i)
    unfold earlier
    have := A.inj x y
    have := f x y; have := f y x
    grind
  refine ⟨u,v,same,⟨?_,?_,mono,?_⟩⟩
  · intro x y h; exact lex (Nat.succ_lt_succ (A.ord x y (.inr (.inl h)))) (A.lim x)
  · intro x y h
    obtain ⟨cx,cy⟩ := side x y h
    have l : gap x < old y := by
      rcases (spec p (fun _ => 0) old x xs).2.2 with e|⟨z,hz,e⟩
      · change gap x = 0 at e; rw [e]; exact Nat.zero_lt_succ _
      · change gap x = old z at e
        rw [e]; exact Nat.succ_lt_succ (A.ord _ _ (.inr (.inr ⟨x,hz,h⟩)))
    exact lex (show target x < target y by simp [target,cx,cy,l]) (A.lim x)
  · intro S
    have sep : distinct u v := by
      have aux (x y : α) (ne : x ≠ y) (i j : Nat) : i*n+a x ≠ j*n+a y := by
        have l : i < j → i*n+a x < j*n+a y := fun r => lex r (A.lim x)
        have r : j < i → j*n+a y < i*n+a x := fun r => lex r (A.lim y)
        have := A.inj x y
        grind
      intro x y ne i j h t
      rcases h with rfl|rfl <;> rcases t with rfl|rfl <;> exact aux x y ne _ _
    apply AnchorRounds.legal sep S
    intro x y h
    have l : old x ≤ target y := by
      have := before x y h; have := lt y; unfold target; split <;> omega
    have step : u x < v y :=
      Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right n l) (A.ord _ _ (.inl h))
    have := mono x; have := mono y
    unfold mix; grind

end
end LinearMatroid.BatchGraph
