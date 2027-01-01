import Std

/-! A star obstructs uniform approximation by integral submodular gradients.
States are subsets of leaves already taken. The two leaf marginals
are translated separately so that both lower bounds are zero. -/
namespace LinearMatroid.StarGrid

structure Scan (S X : Type) where
  left : S → Nat
  live : S → X → Prop
  step : S → X → S
  err : S → Int
  a : S → X → Int
  b : S → X → Int
  offset : X → Int
  limit : Nat
  bounded : ∀ s, 0 ≤ err s ∧ err s ≤ limit
  existsLive : ∀ s, 0 < left s → ∃ x, live s x
  count : ∀ s x, live s x → left (step s x) + 1 = left s
  move : ∀ s x, live s x →
    ((a s x - b s x + offset x ≤ 0 → err s + 1 ≤ err (step s x)) ∧
     (0 < a s x - b s x + offset x → err (step s x) + 1 ≤ err s))
  mono : ∀ s x y, live s x → live (step s x) y →
    live s y ∧ a (step s x) y ≤ a s y ∧ b (step s x) y ≤ b s y
  floor : ∀ s x, live s x → 0 ≤ a s x ∧ 0 ≤ b s x

variable {S X : Type} (r : Scan S X)

def low (s : S) (x : X) := r.a s x - r.b s x + r.offset x ≤ 0

def after (s t : S) := ∀ x, r.live t x →
  r.live s x ∧ r.a t x ≤ r.a s x ∧ r.b t x ≤ r.b s x

theorem phase (s : S) (dir : Bool) :
    ∃ t, after r s t ∧ (∀ x, r.live t x → ¬ (low r t x ↔ dir = true)) ∧
    (r.left s : Int) + (if dir then r.err s else -r.err s) ≤
      (r.left t : Int) + (if dir then r.err t else -r.err t) := by
  classical
  by_cases h : ∃ x, r.live s x ∧ (low r s x ↔ dir = true)
  · obtain ⟨x,hx,p⟩ := h
    have c := r.count s x hx
    obtain ⟨t,ht,done,bill⟩ := phase (r.step s x) dir
    refine ⟨t, ?_, done, ?_⟩
    · intro y hy
      obtain ⟨l,a,b⟩ := ht y hy
      obtain ⟨k,d,e⟩ := r.mono s x y hx l
      exact ⟨k,Int.le_trans a d,Int.le_trans b e⟩
    · have := r.move s x hx
      unfold low at p
      cases dir <;> simp at p bill ⊢ <;> omega
  · exact ⟨s, fun x hx => ⟨hx,Int.le_refl _,Int.le_refl _⟩,
      fun x hx p => h ⟨x,hx,p⟩, Int.le_refl _⟩
termination_by r.left s
decreasing_by omega

theorem obstruction (s : S) (k : Nat)
    (budget : ∀ x, r.live s x → r.a s x + r.b s x < k) :
    r.left s ≤ k * (2*r.limit) := by
  induction k generalizing s with
  | zero =>
    by_cases h : 0 < r.left s
    · obtain ⟨x,hx⟩ := r.existsLive s h
      have := budget x hx
      have := r.floor s x hx
      omega
    · omega
  | succ k ih =>
    obtain ⟨t,st,high,h⟩ := phase r s true
    obtain ⟨u,tu,lows,l⟩ := phase r t false
    have drop : ∀ x, r.live u x → r.a u x + r.b u x < k := by
      intro x hx
      obtain ⟨ht,a,b⟩ := tu x hx
      obtain ⟨hs,c,d⟩ := st x ht
      have f := budget x hs
      have g := high x ht
      have j := lows x hx
      simp [low] at g j
      omega
    have := ih u drop
    have := r.bounded s
    have := r.bounded t
    have := r.bounded u
    simp at h l
    rw [Nat.succ_mul]
    omega

end LinearMatroid.StarGrid
