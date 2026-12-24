import Std

/-! Disjoint branch sets from sampled paths in a comparison graph. -/
namespace LinearMatroid.ReachMinor
variable {V I : Type} {E : V → V → Prop}

inductive Walk (E : V → V → Prop) (x : V) : V → Prop
  | refl : Walk E x x
  | step {y z} : Walk E x y → E y z → Walk E x z

theorem Walk.trans {x y z : V} (h : Walk E x y) (k : Walk E y z) : Walk E x z := by
  induction k with
  | refl => exact h
  | step _ e ih => exact .step ih e

/-- A walk from the initial to the final region crosses a boundary edge. -/
theorem boundary {x y : V} (p : Walk E x y) (W : V → Prop) (s : W x) (t : ¬ W y) :
    ∃ a b, Walk E x a ∧ W a ∧ E a b ∧ ¬ W b ∧ Walk E b y := by
  induction p with
  | refl => contradiction
  | @step y z _ e ih =>
    by_cases a : W y
    · exact ⟨y,z,by assumption,a,e,t,.refl⟩
    obtain ⟨u,v,p,b,f,c,q⟩ := ih a
    exact ⟨u,v,p,b,f,c,.step q e⟩

def inside (E : V → V → Prop) (S : V → Prop) (x y : V) :=
  S x ∧ S y ∧ E x y

theorem restrict {x y : V} (p : Walk E x y) (S : V → Prop)
    (all : ∀ a, Walk E x a → Walk E a y → S a) :
    Walk (inside E S) x y := by
  induction p with
  | refl => exact .refl
  | @step y z q e ih =>
    exact .step (ih fun a h k => all a h (.step k e))
      ⟨all y q (.step .refl e),all z (.step q e) .refl,e⟩

/-- The two sides are connected even by directed walks to or from
their respective roots. Distinct indices must have disjoint branches. -/
structure Model (E : V → V → Prop) (s t : I → V) where
  L : I → V → Prop
  R : I → V → Prop
  start : ∀ i, L i (s i)
  finish : ∀ j, R j (t j)
  left : ∀ i v, L i v → Walk (inside E (L i)) (s i) v
  right : ∀ j v, R j v → Walk (inside E (R j)) v (t j)
  ll : ∀ i j v, L i v → L j v → i = j
  rr : ∀ i j v, R i v → R j v → i = j
  lr : ∀ i j v, L i v → R j v → False
  link : ∀ i j, ∃ a b, L i a ∧ E a b ∧ R j b

/-- For each pair take a crossing edge whose tail no other sampled
source reaches and whose head reaches no other sampled endpoint. -/
theorem branches (s t : I → V) (W : V → Prop)
    (down : ∀ a b, Walk E a b → W b → W a)
    (start : ∀ i, W (s i)) (finish : ∀ j, ¬ W (t j))
    (cross : ∀ i j, ∃ a b, Walk E (s i) a ∧ W a ∧ E a b ∧ ¬ W b ∧ Walk E b (t j) ∧
      (∀ k, Walk E (s k) a → k = i) ∧ (∀ k, Walk E b (t k) → k = j))
    (base : I) : Nonempty (Model E s t) := by
  let L := fun i a => W a ∧ Walk E (s i) a ∧ ∀ k, Walk E (s k) a → k = i
  let R := fun j b => ¬ W b ∧ Walk E b (t j) ∧ ∀ k, Walk E b (t k) → k = j
  refine ⟨⟨L,R,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i
    obtain ⟨_,_,p,_,_,_,_,u,_⟩ := cross i base
    exact ⟨start i,.refl,fun k h => u k (h.trans p)⟩
  · intro j
    obtain ⟨_,_,_,_,_,_,q,_,v⟩ := cross base j
    exact ⟨finish j,.refl,fun k h => v k (q.trans h)⟩
  · rintro i a ⟨w,p,u⟩
    exact restrict p _ fun v h k => ⟨down v a k w,h,fun j r => u j (r.trans k)⟩
  · rintro j b ⟨w,p,u⟩
    exact restrict p _ fun v h k => ⟨fun f => w (down b v h f),k,fun i r => u i (h.trans r)⟩
  · exact fun _ _ _ u v => v.2.2 _ u.2.1
  · exact fun _ _ _ u v => v.2.2 _ u.2.1
  · exact fun _ _ _ u v => v.1 u.1
  · intro i j
    obtain ⟨a,b,p,w,e,f,q,u,v⟩ := cross i j
    exact ⟨a,b,⟨w,p,u⟩,e,⟨f,q,v⟩⟩

/-- Assign a vertex to the first marked vertex it can reach. -/
theorem shattered (t : Nat → V) (h : Nat)
    (one : ∀ i, i < h → ∃ a, Walk E a (t i) ∧
      ∀ k, k < h → Walk E a (t k) → k = i)
    (two : ∀ i j, i < j → j < h → ∃ a, Walk E a (t i) ∧ Walk E a (t j) ∧
      ∀ k, k < h → Walk E a (t k) → k = i ∨ k = j) :
    ∃ S : Nat → V → Prop,
      (∀ i, i < h → S i (t i)) ∧
      (∀ i v, S i v → Walk (inside E (S i)) v (t i)) ∧
      (∀ i j v, S i v → S j v → i = j) ∧
      (∀ i j, i < j → j < h → ∃ a b, S i a ∧ E a b ∧ S j b) := by
  let S := fun i v => Walk E v (t i) ∧ ∀ k, k < i → ¬ Walk E v (t k)
  refine ⟨S,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨_,p,u⟩ := one i hi
    refine ⟨.refl,?_⟩
    intro k hk q
    have := u k (by omega) (p.trans q)
    omega
  · rintro i v ⟨p,u⟩
    exact restrict p _ fun a r s => ⟨s,fun k hk q => u k hk (r.trans q)⟩
  · rintro i j v ⟨p,u⟩ ⟨q,w⟩
    have a : ¬ i < j := fun e => w i e p
    have b : ¬ j < i := fun e => u j e q
    omega
  · intro i j ij hj
    obtain ⟨x,p,q,u⟩ := two i j ij hj
    obtain ⟨_,r,v⟩ := one j hj
    have ne : ¬ Walk E (t j) (t i) := by
      intro a
      have := v i (by omega) (r.trans a)
      omega
    obtain ⟨a,b,m,w,e,f,n⟩ := boundary q (fun y => Walk E y (t i)) p ne
    refine ⟨a,b,⟨w,?_⟩,e,⟨n,?_⟩⟩
    · intro k hk l
      have := u k (by omega) (m.trans l)
      omega
    · intro k hk l
      have eq : k = i := (u k (by omega) ((Walk.step m e).trans l)).resolve_right (by omega)
      exact f (eq ▸ l)

end LinearMatroid.ReachMinor
