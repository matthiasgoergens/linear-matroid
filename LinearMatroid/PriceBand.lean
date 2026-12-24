import LinearMatroid.Cover

/-! Effective price coordinates and interval tests. The first part
uses integers only as order labels. The LP/graph identification is
external. The second part is rank-only. -/
namespace LinearMatroid.PriceBand
variable {α : Type}

def feasible (B : Mask α) (edge : α → α → Prop) (w p : α → Int) :=
  (∀ i, B i → w i ≤ p i) ∧ (∀ i, ¬ B i → p i ≤ w i) ∧
  (∀ i j, edge i j → p i ≤ p j)

def admissible (B : Mask α) (edge : α → α → Prop) (w : α → Int)
    (x : α) (v : Int) :=
  (B x → w x ≤ v) ∧ (¬ B x → v ≤ w x) ∧
  (∀ j, edge x j → v ≤ w j) ∧ (∀ i, edge i x → w i ≤ v)

/-- Projecting the exchange inequalities on one coordinate is exact.
All other coordinates can be left at their input weights. -/
theorem project (B : Mask α) (edge : α → α → Prop) (w : α → Int)
    (ends : ∀ i j, edge i j → B i ∧ ¬ B j)
    (optimal : ∀ i j, edge i j → w i ≤ w j) (x : α) (v : Int) :
    (∃ p, feasible B edge w p ∧ p x = v) ↔ admissible B edge w x v := by
  classical
  constructor
  · rintro ⟨p,⟨a,b,c⟩,rfl⟩
    exact ⟨a x,b x,fun j h => Int.le_trans (c x j h) (b j (ends x j h).2),
      fun i h => Int.le_trans (a i (ends i x h).1) (c i x h)⟩
  · rintro ⟨a,b,c,d⟩
    refine ⟨fun i => if i = x then v else w i, ⟨?_,?_,?_⟩, by simp⟩
    · intro i hi; simp only; split <;> grind
    · intro i hi; simp only; split <;> grind
    · intro i j h
      simp only; split <;> split <;> grind

def below (w : α → Int) (x : α) (t : Int) : Mask α :=
  fun y => y ≠ x ∧ w y ≤ t

/-- At cut t the price exceeds t precisely when x still raises rank.
Increasing the other weights can only move the crossing later. -/
def above (M : Rank α) (w : α → Int) (x : α) (t : Int) :=
  M.r (below w x t) < M.r (add x (below w x t))

theorem monotone (M : Rank α) (l u : α → Int) (x : α)
    (le : ∀ y, y ≠ x → l y ≤ u y) (t : Int) :
    above M l x t → above M u x t :=
  Rank.smaller (fun y h => ⟨h.1,Int.le_trans (le y h.1) h.2⟩)

theorem envelope (M : Rank α) (l w u : α → Int) (x : α)
    (box : ∀ y, y ≠ x → l y ≤ w y ∧ w y ≤ u y) (t : Int) :
    (∀ z : α → Int, (∀ y, y ≠ x → l y ≤ z y ∧ z y ≤ u y) →
      above M z x t) ↔ above M l x t := by
  constructor
  · exact fun h => h l (fun y hy => ⟨Int.le_refl _,Int.le_trans
      (box y hy).1 (box y hy).2⟩)
  · exact fun h z hz => monotone M l z x (fun y hy => (hz y hy).1) t h

theorem possible (M : Rank α) (l w u : α → Int) (x : α)
    (box : ∀ y, y ≠ x → l y ≤ w y ∧ w y ≤ u y) (t : Int) :
    (∃ z : α → Int, (∀ y, y ≠ x → l y ≤ z y ∧ z y ≤ u y) ∧
      above M z x t) ↔ above M u x t := by
  constructor
  · rintro ⟨z,hz,h⟩
    exact monotone M z u x (fun y hy => (hz y hy).2) t h
  · exact fun h => ⟨u,fun y hy => ⟨Int.le_trans
      (box y hy).1 (box y hy).2,Int.le_refl _⟩,h⟩

/-- A possible strict pivot prefix is a down-set containing all
predecessors and excluding the pivot. Each extremum is itself a cut. -/
def cut (lt : α → α → Prop) (z : α) (S : Mask α) :=
  ¬ S z ∧ (∀ y, lt y z → S y) ∧ (∀ a b, lt a b → S b → S a)

def early (lt : α → α → Prop) (z : α) : Mask α := fun y => lt y z
def late (lt : α → α → Prop) (z : α) : Mask α := fun y => y ≠ z ∧ ¬ lt z y

theorem extremes (lt : α → α → Prop) (irr : ∀ x, ¬ lt x x)
    (tr : ∀ a b c, lt a b → lt b c → lt a c) (z : α) :
    cut lt z (early lt z) ∧ cut lt z (late lt z) ∧
    ∀ S, cut lt z S → Sub (early lt z) S ∧ Sub S (late lt z) := by
  unfold cut early late Sub
  grind

def raises (M : Rank α) (x : α) (S : Mask α) :=
  let A := fun y => S y ∧ y ≠ x
  M.r A < M.r (add x A)

theorem exactCuts (M : Rank α) (x z : α) (lt : α → α → Prop)
    (irr : ∀ y, ¬ lt y y)
    (tr : ∀ a b c, lt a b → lt b c → lt a c) :
    ((∀ S, cut lt z S → raises M x S) ↔ raises M x (late lt z)) ∧
    ((∃ S, cut lt z S ∧ raises M x S) ↔ raises M x (early lt z)) := by
  obtain ⟨a,b,h⟩ := extremes lt irr tr z
  refine ⟨⟨fun all => all _ b, ?_⟩, ⟨?_,fun r => ⟨_,a,r⟩⟩⟩
  · intro r S ok
    exact Rank.smaller (fun y hy => ⟨(h S ok).2 y hy.1,hy.2⟩) r
  · rintro ⟨S,ok,r⟩
    exact Rank.smaller (fun y hy => ⟨(h S ok).1 y hy.1,hy.2⟩) r

end LinearMatroid.PriceBand
