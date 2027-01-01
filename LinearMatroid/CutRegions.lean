import LinearMatroid.CutAtoms

/-! Approximate mutual refinement of partitions and its two graph costs. -/
namespace LinearMatroid.CutRegions
open CutAtoms
variable {α : Type}

private theorem permSum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ a b => exact a.trans b

/-- Distribute intersection sizes over two bins. The smaller bin
pays at least half the mass outside a largest intersection. -/
theorem balance (xs : List Nat) (m : Nat) (bound : ∀ x ∈ xs, x ≤ m) :
    ∃ l r : List Nat, (l ++ r).Perm xs ∧ l.sum ≤ r.sum ∧
      xs.sum ≤ 2*l.sum + m := by
  induction xs with
  | nil => exact ⟨[],[],.refl _,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨l,r,p,h,t⟩ := ih (fun y hy => bound y (by simp [hy]))
    have e := permSum p
    rw [List.sum_append] at e
    have hx := bound x (by simp)
    by_cases a : x + l.sum ≤ r.sum
    · exact ⟨x::l,r,p.cons x,by simp; omega,by simp; omega⟩
    · refine ⟨r,x::l,List.Perm.trans List.perm_append_comm (p.cons x),?_,?_⟩
      · simp; omega
      · simp; omega

def boundary (es : List (Arc α)) (p : α → Nat) : Nat :=
  (es.filter fun e => p e.1 != p e.2).length

def mistakes (vs : List α) (p q : α → Nat) (f : Nat → Nat) :=
  size vs (fun x => f (p x) != q x)

/-- A partition that approximately refines every low-cut partition
in the direction of predicting its labels from our own labels. -/
def test (vs : List α) (es : List (Arc α)) (B k : Nat) (p : α → Nat) :=
  boundary es p ≤ B ∧ ∀ q, boundary es q ≤ B → ∃ f, mistakes vs p q f ≤ k

theorem reciprocal {vs : List α} {es : List (Arc α)} {B k : Nat} {p q : α → Nat}
    (hp : test vs es B k p) (hq : test vs es B k q) :
    (∃ f, mistakes vs p q f ≤ k) ∧ (∃ g, mistakes vs q p g ≤ k) :=
  ⟨hp.2 q hq.1,hq.2 p hp.1⟩

/-- Count incidences of an arbitrary exceptional set, with multiplicity. -/
def hits (es : List (Arc α)) (s : Mask α) :=
  (es.filter fun e => s e.1 || s e.2).length

theorem transfer (es : List (Arc α)) (p q : α → Nat) (f : Nat → Nat) :
    boundary es q ≤ boundary es p + hits es (fun x => f (p x) != q x) := by
  induction es with
  | nil => simp [boundary,hits]
  | cons e es ih =>
    simp only [boundary,hits,List.filter_cons] at *
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> try omega
    grind

theorem budgets (vs : List α) (es full matching : List (Arc α))
    (p q : α → Nat) (d B k : Nat)
    (hp : test vs es B k p) (hq : test vs es B k q)
    (degree : ∀ s, hits full s ≤ d * size vs s)
    (disjoint : ∀ s, hits matching s ≤ size vs s) :
    boundary full q ≤ boundary full p + d*k ∧
    boundary matching p ≤ boundary matching q + k := by
  obtain ⟨⟨f,hf⟩,⟨g,hg⟩⟩ := reciprocal hp hq
  unfold mistakes at hf hg
  constructor
  · exact Nat.le_trans (transfer full p q f)
      (Nat.add_le_add_left (Nat.le_trans (degree _) (Nat.mul_le_mul_left d hf)) _)
  · exact Nat.le_trans (transfer matching q p g)
      (Nat.add_le_add_left (Nat.le_trans (disjoint _) hg) _)

/-- After discarding errors of both maps, their restrictions
identify the same equivalence relation. -/
theorem common (p q : α → Nat) (f g : Nat → Nat) (x y : α)
    (a : f (p x) = q x) (b : f (p y) = q y)
    (c : g (q x) = p x) (d : g (q y) = p y) :
    p x = p y ↔ q x = q y := by grind

/-- If a vote flips, the original margin is charged to discarded
or inserted voters. Abstentions have weight zero. -/
theorem flip (votes against removed added kept : Nat)
    (left : votes ≤ kept + removed)
    (wrong : kept ≤ against + added) :
    votes - against ≤ removed + added := by omega

theorem spoiled (original recovered votes against removed added kept c : Nat)
    (margin : original ≤ c * (votes - against))
    (volume : recovered ≤ original + added)
    (left : votes ≤ kept + removed)
    (wrong : kept ≤ against + added) :
    recovered ≤ (c+1) * (removed + added) := by
  have := Nat.mul_le_mul_left c (flip votes against removed added kept left wrong)
  rw [Nat.add_mul,Nat.one_mul]
  omega

end LinearMatroid.CutRegions
