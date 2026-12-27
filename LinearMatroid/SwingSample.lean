import LinearMatroid.Swing

/-! Extremal tests and localisation between sampled thresholds.
See SWING_SAMPLE.md. -/
namespace LinearMatroid.Swing
open InversionMatch
variable {α : Type} (M : Rank α) (p : α → α → Prop)

def FirstRule (T : Mask α) (x : α) :=
  ∀ q, Legal p q → (∀ y, T y → y ≠ x → q.pos x < q.pos y) → win M q x

def LastRule (T : Mask α) (x : α) :=
  ∀ q, Legal p q → (∀ y, T y → y ≠ x → q.pos y < q.pos x) → ¬ win M q x

theorem ruleExists (t : List α) (nd : t.Nodup)
    (noSwitch : let T := fun y => y ∈ t
      ¬ ((∀ x y, T x → T y → ¬ p x y) ∧
        M.r (attach (before p T) t) = M.r (before p T) + t.length ∧
        M.r (attach (late p T) t) = M.r (late p T))) :
    ∃ x ∈ t, FirstRule M p (fun y => y ∈ t) x ∨ LastRule M p (fun y => y ∈ t) x := by
  apply Classical.byContradiction
  intro h
  have e : Extremes M p (fun y => y ∈ t) := by
    intro x hx
    constructor
    · apply Classical.byContradiction
      intro f
      exact h ⟨x,hx,Or.inr (fun q l a w => f ⟨q,l,w,a⟩)⟩
    · apply Classical.byContradiction
      intro f
      exact h ⟨x,hx,Or.inl (fun q l a =>
        Classical.byContradiction fun w => f ⟨q,l,w,a⟩)⟩
  exact noSwitch ⟨(swing M p e).1,count M p e t nd (fun _ h => h)⟩

/-- A threshold for one nominated rule is its first or last endpoint.
The full search retains the latest lower and earliest upper thresholds. -/
def Lower (q : Order α) (x y : α) :=
  ∃ T, FirstRule M p T x ∧ T y ∧ y ≠ x ∧
    ∀ z, T z → z ≠ x → q.pos y ≤ q.pos z
def Upper (q : Order α) (x y : α) :=
  ∃ T, LastRule M p T x ∧ T y ∧ y ≠ x ∧
    ∀ z, T z → z ≠ x → q.pos z ≤ q.pos y

theorem lowerTest {q : Order α} (l : Legal p q) {x y : α}
    (a : Lower M p q x y) (test : q.pos x < q.pos y) : win M q x := by
  obtain ⟨_,f,_,_,m⟩ := a
  exact f q l fun z tz ne => Nat.lt_of_lt_of_le test (m z tz ne)

theorem upperTest {q : Order α} (l : Legal p q) {x y : α}
    (a : Upper M p q x y) (test : q.pos y < q.pos x) : ¬ win M q x := by
  obtain ⟨_,f,_,_,m⟩ := a
  exact f q l fun z tz ne => Nat.lt_of_le_of_lt (m z tz ne) test

theorem locate {q : Order α} (l : Legal p q) {x y z : α} {b : Nat}
    (near : q.pos x ≤ q.pos y + b ∧ q.pos y ≤ q.pos x + b)
    (threshold : (Lower M p q x z ∧ q.pos y ≤ q.pos z) ∨
      (Upper M p q x z ∧ q.pos z ≤ q.pos y)) :
    (q.pos x < q.pos z ∧ win M q x) ∨
    (q.pos z < q.pos x ∧ ¬ win M q x) ∨
    (q.pos x ≤ q.pos z + b ∧ q.pos z ≤ q.pos x + b) := by
  rcases threshold with ⟨a,h⟩ | ⟨a,h⟩
  · by_cases t : q.pos x < q.pos z
    · exact Or.inl ⟨t,lowerTest M p l a t⟩
    exact Or.inr (Or.inr (by omega))
  · by_cases t : q.pos z < q.pos x
    · exact Or.inr (Or.inl ⟨t,upperTest M p l a t⟩)
    exact Or.inr (Or.inr (by omega))
end LinearMatroid.Swing
