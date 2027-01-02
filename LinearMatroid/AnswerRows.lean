import LinearMatroid.OrientedRows

/-! Opposite compulsory comparisons between two answer cells. -/
namespace LinearMatroid.AnswerRows
open InversionMatch ExchangeCover SwapComponents OrientedRows
variable {α : Type} {M : Rank α} {A B : α → α → Prop} {p q : α → Order α}
  {t : Order α} {x y z : α}

def common (A B : α → α → Prop) (u v : α) := A u v ∧ B u v

/-- q delays the target to the end of its first-cell window,
p brings it to the start of the second-cell window. -/
theorem opposite (hq : respects A (q y)) (hp : respects B (p y))
    (late : ∀ x, (q y).pos y < (q y).pos x → A y x)
    (early : ∀ x, (p y).pos x < (p y).pos y → B x y)
    (a : win M (q y) y) (b : ¬ win M (p y) y) :
    ∃ x, hit M q p y x ∧ win M (p y) x ∧ edge M (common A B) y x ∧ A y x ∧ B x y := by
  obtain ⟨x,d⟩ := existsDot a (p y)
  have w := source (transpose d)
  have ne : y ≠ x := fun h => b (h.symm ▸ w)
  have c : respects (common A B) (q y) := fun i j e => hq i j e.1
  have f : respects (common A B) (p y) := fun i j e => hp i j e.2
  obtain ⟨e,u,v⟩ := square c f d ne
  exact ⟨x,⟨d,v⟩,w,e,late x u,early x v⟩

theorem nesting (tr : ∀ a b c, A a b → A b c → A a c)
    (ts : ∀ a b c, B a b → B b c → B a c)
    (hq : ∀ y, respects A (q y)) (hp : ∀ y, respects B (p y))
    (late : ∀ y x, (q y).pos y < (q y).pos x → A y x)
    (early : ∀ y x, (p y).pos x < (p y).pos y → B x y)
    (tie : ∀ y u v, (p y).pos u < (p y).pos y → (p y).pos v < (p y).pos y →
      ((p y).pos u < (p y).pos v ↔ t.pos u < t.pos v)) :
    nested (common A B) q p := by
  intro y z yz
  refine ⟨hq z _ _ yz.1,?_,?_⟩
  · intro u h
    have e := hq y _ _ yz.1
    have ne : (q z).pos u ≠ (q z).pos z := by
      intro d
      have := (q z).inj d
      subst u; omega
    by_cases a : (q z).pos z < (q z).pos u
    · have := hq y _ _ (tr _ _ _ yz.1 (late z u a))
      omega
    · omega
  · intro x xy u ux
    have sub (v : α) (e : (p y).pos v < (p y).pos y) : (p z).pos v < (p z).pos z :=
      hp z _ _ (ts _ _ _ (early y v e) yz.2)
    have uy := Nat.lt_trans ux xy
    exact (tie z u x (sub _ uy) (sub _ xy)).mpr ((tie y u x uy xy).mp ux)

theorem antichain (h : nested (common A B) q p)
    (a : hit M q p y x) (b : hit M q p z x) :
    ¬ common A B y z ∧ ¬ common A B z y :=
  ⟨distinct h a b,distinct h b a⟩

end LinearMatroid.AnswerRows
