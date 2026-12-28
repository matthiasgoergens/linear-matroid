import Std

/-! Exact equivalence between completion by true requests of bounded
triangular length and monotone routing through gap prices. A directed
tree edge is represented by its source side. -/
namespace LinearMatroid.TreeSlots
open Classical
variable {V : Type}

abbrev Cut (V : Type) := V → Prop
def sub (a b : Cut V) := ∀ x, a x → b x
def crosses (a : Cut V) (x y : V) := a x ∧ ¬a y

structure Layout (V : Type) where
  use : Cut V → Prop
  nested : ∀ a b x y, use a → use b → crosses a x y → crosses b x y →
    sub a b ∨ sub b a

def width (T : Layout V) (E : V → V → Prop) (k : Nat) :=
  ∀ (a : Cut V), T.use a → ∀ x y : Fin (k+1) → V,
    (∀ i, crosses a (x i) (y i) ∧ E (x i) (y i)) →
    ∃ i j, i < j ∧ E (x j) (y i)

abbrev Slots (V : Type) := Cut V → Nat → Prop
def capacity (T : Layout V) (S : Slots V) (k : Nat) :=
  ∀ (a : Cut V), T.use a → ∀ f : Fin (k+1) → Nat,
    (∀ i, S a (f i)) → ∃ i j, i < j ∧ f j ≤ f i

def route (T : Layout V) (r : V → Nat) (S : Slots V) (x y : V) :=
  r x < r y ∧ ∃ f : Cut V → Nat,
    (∀ a, T.use a → crosses a x y → S a (f a) ∧ r x ≤ f a ∧ f a < r y) ∧
    (∀ a b, T.use a → T.use b → crosses a x y → crosses b x y → sub a b → f a ≤ f b)

variable {T : Layout V} {r : V → Nat} {E : V → V → Prop} {S : Slots V}

theorem routedWidth {k : Nat} (h : capacity T S k) :
    width T (route T r S) k := by
  intro c hc x y matchers
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice <| fun i => (matchers i).2.2
  have cut := fun i => (hf i).1 c hc (matchers i).1
  obtain ⟨i,j,lt,le⟩ := h c hc (fun i => f i c) (fun i => (cut i).1)
  refine ⟨i,j,lt,?_⟩
  have low := (cut j).2.1
  have high := (cut i).2.2
  have cross : crosses c (x j) (y i) := ⟨(matchers j).1.1, (matchers i).1.2⟩
  have before (a : Cut V) (ha : crosses a (x j) (y i)) (ac : sub a c) :
      crosses a (x j) (y j) := ⟨ha.1, fun u => (matchers j).1.2 (ac _ u)⟩
  have after (a : Cut V) (ha : T.use a) (d : crosses a (x j) (y i)) (ac : ¬sub a c) :
      sub c a ∧ crosses a (x i) (y i) := by
    have ca := (T.nested a c _ _ ha hc d cross).resolve_left ac
    exact ⟨ca, ca _ (matchers i).1.1, d.2⟩
  refine ⟨by omega, (fun a => if sub a c then f j a else f i a), ?_, ?_⟩
  · intro a ha d
    dsimp
    split
    · rename_i ac
      have u := before a d ac
      have l := (hf j).1 a ha u
      have := (hf j).2 a c ha hc u (matchers j).1 ac
      exact ⟨l.1, l.2.1, by omega⟩
    · rename_i ac
      obtain ⟨ca,u⟩ := after a ha d ac
      have l := (hf i).1 a ha u
      have := (hf i).2 c a hc ha (matchers i).1 u ca
      exact ⟨l.1, by omega, l.2.2⟩
  · intro a b ha hb da db ab
    dsimp
    by_cases bc : sub b c
    · have ac : sub a c := fun z hz => bc _ (ab z hz)
      rw [ite_eq_left ac, ite_eq_left bc]
      exact (hf j).2 a b ha hb (before a da ac) (before b db bc) ab
    rw [ite_eq_right bc]
    obtain ⟨cb,v⟩ := after b hb db bc
    split
    · rename_i ac
      have := (hf j).2 a c ha hc (before a da ac) (matchers j).1 ac
      have := (hf i).2 c b hc hb (matchers i).1 v cb
      omega
    · rename_i ac
      exact (hf i).2 a b ha hb (after a ha da ac).2 v ab

def first (E : V → V → Prop) (r : V → Nat) (a : Cut V) (x : V) (p : Nat) :=
  ∃ y, E x y ∧ ¬a y ∧ r y = p+1 ∧ ∀ z, E x z → ¬a z → p < r z

theorem minimum (P : V → Prop) (r : V → Nat) (y : V) (hy : P y) :
    ∃ z, P z ∧ ∀ u, P u → r z ≤ r u := by
  suffices ∀ n, ∀ a, P a → r a = n → ∃ z, P z ∧ ∀ u, P u → r z ≤ r u from
    this (r y) y hy rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a ha eq
    by_cases h : ∃ u, P u ∧ r u < n
    · obtain ⟨u,hu,lt⟩ := h
      exact ih (r u) lt u hu rfl
    · exact ⟨a,ha,fun u hu => by
        have : ¬r u < n := fun t => h ⟨u,hu,t⟩
        omega⟩

def table (E : V → V → Prop) (r : V → Nat) : Slots V :=
  fun a p => ∃ x, a x ∧ first E r a x p

theorem tableCapacity {k : Nat} (h : width T E k) : capacity T (table E r) k := by
  intro a ha f mem
  obtain ⟨x, hx⟩ := Classical.axiomOfChoice <| mem
  obtain ⟨y, hy⟩ := Classical.axiomOfChoice <| fun i => (hx i).2
  obtain ⟨i,j,lt,e⟩ := h a ha x y (fun i =>
    ⟨⟨(hx i).1,(hy i).2.1⟩,(hy i).1⟩)
  have := (hy j).2.2.2 _ e (hy i).2.1
  have := (hy i).2.2.1
  exact ⟨i,j,lt,by omega⟩

theorem tableRoute (trueE : ∀ a b, E a b → r a < r b) {x y : V} (e : E x y) :
    route T r (table E r) x y := by
  have avail (a : Cut V) : ∃ p, crosses a x y → first E r a x p := by
    by_cases h : crosses a x y
    · obtain ⟨z,⟨ez,nz⟩,lo⟩ := minimum (fun u => E x u ∧ ¬a u) r y ⟨e,h.2⟩
      have := trueE _ _ ez
      exact ⟨r z - 1,fun _ => ⟨z,ez,nz,by omega,fun u eu nu => by
        have := lo u ⟨eu,nu⟩
        omega⟩⟩
    · exact ⟨0, fun c => False.elim (h c)⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice <| avail
  refine ⟨trueE _ _ e, f, ?_, ?_⟩
  · intro a _ d
    obtain ⟨z,ez,_,eq,lo⟩ := hf a d
    have := trueE _ _ ez
    exact ⟨⟨x,d.1,hf a d⟩,by omega,lo y e d.2⟩
  · intro a b _ _ da db ab
    obtain ⟨z,ez,nz,eq,_⟩ := hf b db
    obtain ⟨_,_,_,_,lo⟩ := hf a da
    have := lo z ez (fun u => nz (ab _ u))
    omega

theorem completion (T : Layout V) (r : V → Nat) (requests : V → V → Prop) (k : Nat) :
    (∃ E, width T E k ∧ (∀ x y, E x y → r x < r y) ∧ ∀ x y, requests x y → E x y) ↔
    ∃ S, capacity T S k ∧ ∀ x y, requests x y → route T r S x y := by
  constructor
  · rintro ⟨E,h,t,m⟩
    exact ⟨table E r,tableCapacity h,fun x y e => tableRoute t (m x y e)⟩
  · rintro ⟨S,h,m⟩
    exact ⟨route T r S,routedWidth h,fun _ _ e => e.1,m⟩

end LinearMatroid.TreeSlots

namespace LinearMatroid.TreeSlots

/-- A descending price path in block coordinates must use a distant
slot on one entire outer quarter of its spine segment. -/
def distant (j q L : Nat) : Prop :=
  j ≤ q + L ∧ q ≤ j + L ∧ (
    4*j + L ≤ 4*q ∨ 4*q + L ≤ 4*j)

theorem quarter (a t : Nat) (f : Nat → Nat)
    (bounds : ∀ j, a ≤ j → j < a+4*t → a ≤ f j ∧ f j ≤ a+4*t)
    (desc : ∀ i j, a ≤ i → i ≤ j → j < a+4*t → f j ≤ f i) :
    (∀ j, a ≤ j → j < a+t → distant j (f j) (4*t)) ∨
    (∀ j, a+3*t ≤ j → j < a+4*t → distant j (f j) (4*t)) := by
  by_cases high : a+2*t ≤ f (a+2*t)
  · left
    intro j lo hi
    have := bounds j lo (by omega)
    have := desc j (a+2*t) lo (by omega) (by omega)
    unfold distant
    omega
  · right
    intro j lo hi
    have := bounds j (by omega) hi
    have := desc (a+2*t) j (by omega) (by omega) hi
    unfold distant
    omega

theorem scaleUnique (j q L R : Nat) (pos : 0 < L) (sep : 8*L ≤ R)
    (small : distant j q L) (big : distant j q R) : False := by
  unfold distant at *
  omega

end LinearMatroid.TreeSlots
