import LinearMatroid.TreePrices

/-! An order-independent tree has limited capacity for adjacent links.
See FOURIER_SWITCH.md for the family of binary matroids. -/
namespace LinearMatroid.FourierSwitch
open TreePrices
variable {α : Type}

structure Receipt (time : α → Nat) (W : α → Prop) (mark : (α → Prop) → Prop)
    (x y : α) (S : α → Prop) : Prop where
  first : First mark (· = y) S
  inside : S x
  masked : W x
  early : ∀ z, W z → S z → time z < time y
  adj : time y = time x + 1

/-- For a fixed orientation of a node cut there is at most one adjacent receipt.
Both links must use the same mask and marks. -/
theorem bottleneck {time : α → Nat} (inj : ∀ a b, time a = time b → a = b)
    {W : α → Prop} {mark : (α → Prop) → Prop} {x y u v : α} {S T A : α → Prop}
    (compatible : ∀ U, mark U → ∀ z, U z → A z →
      (∀ a, U a → A a) ∨ (∀ a, A a → U a))
    (p : Receipt time W mark x y S) (q : Receipt time W mark u v T)
    (side : (A x ∧ ¬A y ∧ A u ∧ ¬A v) ∨ (¬A x ∧ A y ∧ ¬A u ∧ A v)) :
    (x,y) = (u,v) := by
  have covers (U : α → Prop) (h : mark U) a b (ha : U a) (hb : U b)
      (i : A a) (o : ¬ A b) : ∀ z, A z → U z :=
    (compatible U h a ha i).resolve_left fun bad => o (bad b hb)
  have sy := p.first.2.1 y rfl
  have tv := q.first.2.1 v rfl
  have both : S u ∧ T x := by
    rcases side with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩
    · exact ⟨covers S p.first.1 x y p.inside sy a b u c,
        covers T q.first.1 u v q.inside tv c d x a⟩
    · have sv := covers S p.first.1 y x sy p.inside b a v d
      have ty := covers T q.first.1 v u tv q.inside d c y b
      exact ⟨q.first.2.2 S p.first.1 (by rintro _ rfl; exact sv) u q.inside,
        p.first.2.2 T q.first.1 (by rintro _ rfl; exact ty) x p.inside⟩
  have := p.early u q.masked both.1
  have := q.early x p.masked both.2
  have := p.adj
  have := q.adj
  exact Prod.ext (inj x u (by omega)) (inj y v (by omega))

inductive Tree (α : Type) where
  | leaf (x : α)
  | fork (l r : Tree α)

def leaves : Tree α → List α
  | .leaf x => [x]
  | .fork l r => leaves l ++ leaves r

def Cuts (H : α → α → Prop) (k : Nat) (s : List α) :=
  ∃ E : List (α × α), E.length ≤ k ∧ ∀ x y, H x y → (x,y) ∉ E → (x ∈ s ↔ y ∈ s)

def Good (H : α → α → Prop) (k : Nat) : Tree α → Prop
  | .leaf x => Cuts H k [x]
  | .fork l r => Cuts H k (leaves l ++ leaves r) ∧ Good H k l ∧ Good H k r

def square (s : List α) := s.flatMap fun x => s.map (x, ·)

theorem area (s : List α) : (square s).length = s.length * s.length := by
  suffices ∀ t : List α, (t.flatMap fun x => s.map (x, ·)).length = t.length * s.length from
    this s
  intro t
  induction t with
  | nil => simp
  | cons x t ih => simp [ih,Nat.add_mul,Nat.add_comm]

variable {H : α → α → Prop} {k b : Nat}

def Pack (H : α → α → Prop) (b k : Nat) (s : List α) :=
  ∃ (r : List α) (E : List (α × α)),
    r.length < b ∧ b * E.length + (2*b*b+k)*r.length ≤ (2*b*b+k)*s.length ∧
    ∀ x y, H x y → (x,y) ∉ E → (x ∈ s → x ∈ r) ∧ (y ∈ s → y ∈ r)

theorem close {s r : List α} {E : List (α × α)}
    (cut : Cuts H k s) (size : r.length ≤ 2*b)
    (budget : b * E.length + (2*b*b+k)*r.length ≤ (2*b*b+k)*s.length)
    (rest : ∀ x y, H x y → (x,y) ∉ E → (x ∈ s → x ∈ r) ∧ (y ∈ s → y ∈ r))
    (pos : 0 < b) : Pack H b k s := by
  by_cases small : r.length < b
  · exact ⟨r,E,small,budget,rest⟩
  obtain ⟨F,cost,cross⟩ := cut
  refine ⟨[],E ++ F ++ square r, pos, ?_, ?_⟩
  · simp only [List.length_append,area,List.length_nil,Nat.mul_zero,Nat.add_zero,
      Nat.mul_add,Nat.add_mul] at *
    have h := Nat.mul_le_mul_left b (Nat.mul_le_mul_right r.length size)
    rw [Nat.mul_left_comm b (2*b), ← Nat.mul_assoc (2*b)] at h
    have g := Nat.mul_le_mul (Nat.le_of_not_gt small) cost
    rw [Nat.mul_comm r.length] at g
    omega
  intro x y xy miss
  simp only [List.mem_append,not_or] at miss
  have a := rest x y xy miss.1.1
  have d := cross x y xy miss.1.2
  have no (hx : x ∈ s) (hy : y ∈ s) : False :=
    miss.2 (List.mem_flatMap.mpr ⟨x,a.1 hx,List.mem_map.mpr ⟨y,a.2 hy,rfl⟩⟩)
  exact ⟨fun h => (no h (d.mp h)).elim,fun h => (no (d.mpr h) h).elim⟩

theorem pack (t : Tree α) (good : Good H k t) (pos : 0 < b) :
    Pack H b k (leaves t) := by
  induction t with
  | leaf x =>
    exact close (r := [x]) (E := []) good (by simp; omega) (by simp [leaves])
      (fun _ _ _ _ => ⟨id,id⟩) pos
  | fork l r il ir =>
    rw [Good] at good
    obtain ⟨a,A,sa,ba,ra⟩ := il good.2.1
    obtain ⟨c,C,sc,bc,rc⟩ := ir good.2.2
    rw [leaves]
    refine close (r := a ++ c) (E := A ++ C) good.1 (by rw [List.length_append]; omega)
      ?_ ?_ pos
    · simp only [List.length_append, Nat.mul_add]
      omega
    intro x y xy miss
    rw [List.mem_append,not_or] at miss
    have u := ra x y xy miss.1
    have v := rc x y xy miss.2
    simp only [List.mem_append]
    exact ⟨Or.imp u.1 v.1,Or.imp u.2 v.2⟩

/-- With k = 2n for n edge-disjoint matchings, b near sqrt n, the
total hit count over the n orders is O(sqrt n * number of leaves). -/
theorem capacity (t : Tree α) (good : Good H k t) (pos : 0 < b)
    (hits : List (α × α)) (unique : hits.Nodup)
    (valid : ∀ p ∈ hits, H p.1 p.2 ∧ p.1 ∈ leaves t ∧ p.2 ∈ leaves t) :
    b * hits.length ≤ (2*b*b+k)*(leaves t).length := by
  obtain ⟨r,E,small,budget,rest⟩ := pack t good pos
  have sub : hits ⊆ E ++ square r := by
    intro p hp
    obtain ⟨h,a,c⟩ := valid p hp
    rw [List.mem_append]
    by_cases miss : p ∈ E
    · exact Or.inl miss
    right
    have u := rest _ _ h miss
    exact List.mem_flatMap.mpr ⟨p.1,u.1 a,List.mem_map.mpr ⟨p.2,u.2 c,rfl⟩⟩
  have le := Nat.mul_le_mul_left b (unique.length_le_of_subset sub)
  rw [List.length_append,area,Nat.mul_add] at le
  have sm := Nat.mul_le_mul_right r.length
    (show b*r.length ≤ 2*b*b+k by
      have := Nat.mul_le_mul (show b ≤ 2*b by omega) (Nat.le_of_lt small)
      omega)
  rw [Nat.mul_assoc b] at sm
  omega

end LinearMatroid.FourierSwitch
