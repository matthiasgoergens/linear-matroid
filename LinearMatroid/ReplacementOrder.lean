import LinearMatroid.Seal

/-! Two extrema maps put both endpoints of every exchange on
a common ordered set of replacement labels. See SEPARATOR_WIRES.md. -/
namespace LinearMatroid.ReplacementOrder
variable {α : Type}

/-- Recover any selection by its multiplicities when the selected
edges are tight. Apply with left prices equal to row minima, then
with right prices equal to column maxima. -/
theorem recover (p : α → Nat) (row : α → Prop) (f : α → α)
    (E F : List (α × α)) (left : (F.map Prod.fst).Perm (E.map Prod.fst))
    (right : (F.map Prod.snd).Perm (E.map Prod.snd))
    (chosen : ∀ e ∈ E, e.2 = f e.1)
    (ordered : ∀ e ∈ F, row e.1 ∧ ¬ row e.2 ∧ p (f e.1) ≤ p e.2)
    (sides : ∀ e ∈ E, row e.1 ∧ ¬ row e.2)
    (inj : ∀ x y, p x = p y → x = y) :
    ∀ e ∈ F, e.2 = f e.1 := by
  classical
  let d := fun x => if row x then p (f x) else p x
  have a : ∀ e ∈ E, d e.1 = d e.2 := by
    intro e h
    simp only [d, ite_eq_left (sides e h).1, ite_eq_right (sides e h).2]
    rw [chosen e h]
  have b : ∀ e ∈ F, d e.1 ≤ d e.2 := by
    intro e h
    obtain ⟨l,r,k⟩ := ordered e h
    simpa only [d, ite_eq_left l, ite_eq_right r] using k
  intro e h
  obtain ⟨l,r,_⟩ := ordered e h
  apply inj
  simpa only [d, ite_eq_left l, ite_eq_right r] using (Seal.noCross d E F a b left right e h).symm

def step (E : α → α → Prop) (f g : α → α) (i j : α) :=
  ∃ s t, E s t ∧ f s = i ∧ f (g t) = j

inductive Path (R : α → α → Prop) : α → α → Prop
  | refl (x) : Path R x x
  | next {x y z} : Path R x y → R y z → Path R x z

/-- Even paths combining unrelated exchanges can be used in the
forecast network. The last two hypotheses attach the labelled leaves. -/
theorem sound (E : α → α → Prop) (p : α → Nat) (f g : α → α)
    (forward : ∀ s t, E s t → p s < p t)
    (low : ∀ s t, E s t → E s (f s) ∧ p (f s) ≤ p t)
    (high : ∀ s t, E s t → E (g t) t ∧ p (f s) ≤ p (f (g t)))
    {s t a b : α} (src : E s a) (dst : E b t)
    (walk : Path (step E f g) (f s) (f (g t))) : p s < p t := by
  have mono {i j : α} (w : Path (step E f g) i j) : p i ≤ p j := by
    induction w with
    | refl => exact Nat.le_refl _
    | next _ e ih =>
      obtain ⟨u,v,h,rfl,rfl⟩ := e
      exact Nat.le_trans ih (high u v h).2
  exact Nat.lt_of_lt_of_le (forward _ _ (low _ _ src).1)
    (Nat.le_trans (mono walk) (low _ _ (high _ _ dst).1).2)

end LinearMatroid.ReplacementOrder
