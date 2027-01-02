import Std

/-! A preassigned key in the intersection separates surviving lists,
unless it was itself deleted. -/
namespace LinearMatroid.CommonPivot
variable {α β : Type}

def separates (lt : α → α → Prop) (X Z A K : α → Prop) :=
  ∀ x z, X x → Z z → ¬ A x → ¬ K z → ¬ lt z x

def violation (lt : α → α → Prop) (X Z A K : α → Prop) (p : α) :=
  (∃ x, X x ∧ ¬ A x ∧ lt p x) ∨ (∃ z, Z z ∧ ¬ K z ∧ lt z p)

theorem pay {lt : α → α → Prop} {X Z A K : α → Prop} {p : α}
    (left : X p) (right : Z p) (ok : separates lt X Z A K)
    (bad : violation lt X Z A K p) : A p ∨ K p := by
  unfold separates at ok
  unfold violation at bad
  grind

theorem certify {lt : α → α → Prop} {X Z A K : α → Prop} {p : α}
    (total : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    (trans : ∀ x y z, lt x y → lt y z → lt x z)
    (clean : ¬ violation lt X Z A K p) : separates lt X Z A K := by
  intro x z hx hz ax kz h
  rcases total p x with l | e | l
  · exact clean (.inl ⟨x,hx,ax,l⟩)
  · subst p
    exact clean (.inr ⟨z,hz,kz,h⟩)
  · exact clean (.inr ⟨z,hz,kz,trans _ _ _ h l⟩)

/-- Charge a whole list of failed requests to distinct marked endpoints,
plus the exceptional requests themselves. -/
theorem count (lt : α → α → Prop) (X Z : β → α → Prop)
    (p : β → α) (A K : List α) (B bad : List β)
    (uniq : bad.Nodup) (distinct : (bad.map p).Nodup)
    (both : ∀ i ∈ bad, X i (p i) ∧ Z i (p i))
    (ok : ∀ i ∈ bad, i ∉ B → separates lt (X i) (Z i) (· ∈ A) (· ∈ K))
    (fail : ∀ i ∈ bad, violation lt (X i) (Z i) (· ∈ A) (· ∈ K) (p i)) :
    bad.length ≤ B.length + A.length + K.length := by
  classical
  let f := fun i => if i ∈ B then Sum.inl i else Sum.inr (p i)
  have inj : (bad.map f).Nodup := by
    unfold List.Nodup at uniq distinct ⊢
    rw [List.pairwise_map] at distinct ⊢
    apply List.Pairwise.imp _ (uniq.and distinct)
    intro i j h eq
    unfold f at eq
    split at eq <;> split at eq <;> grind
  have sub : bad.map f ⊆ B.map Sum.inl ++ (A ++ K).map Sum.inr := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    by_cases b : i ∈ B
    · simp [f,b]
    have h := pay (both i hi).1 (both i hi).2 (ok i hi b) (fail i hi)
    simp [f,b,h]
  have h := List.Nodup.length_le_of_subset inj sub
  simpa [Nat.add_assoc] using h

/-- Scale prefix counts by m. A separating cut costs all but twice
the maximum discrepancy, allowing one tied anchor. -/
theorem discrepancy {m j r x z a b d err loss : Nat}
    (pos : 0 < m) (cut : r ≤ m)
    (left : j ≤ x + loss) (right : j ≤ z + loss)
    (high : (m-r)*x ≤ m*(a+err))
    (low : r*z ≤ m*(b+err))
    (pay : a+b ≤ d+1) :
    j ≤ d + 1 + 2*err + loss := by
  have l := Nat.mul_le_mul_left (m-r) left
  have h := Nat.mul_le_mul_left r right
  rw [Nat.mul_add] at l h
  apply Nat.le_of_mul_le_mul_left _ pos
  have parts (t : Nat) : (m-r)*t + r*t = m*t := by
    rw [← Nat.add_mul, Nat.sub_add_cancel cut]
  have total := Nat.mul_le_mul_left m pay
  rw [Nat.mul_add] at total
  rw [Nat.mul_add] at high low
  have := parts j
  have := parts loss
  rw [Nat.mul_add, Nat.mul_add m (d+1), Nat.mul_left_comm m 2 err]
  omega

end LinearMatroid.CommonPivot
