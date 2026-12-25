import Std

/-! Local certificates for TREE_PRICES.md. Positions name labels in true
order. The algorithm has access only to the relation cert. -/
namespace LinearMatroid.TreePrices

variable {α : Type} {mark : (α → Prop) → Prop}

def First (mark : (α → Prop) → Prop) (A S : α → Prop) : Prop :=
  mark S ∧ (∀ x, A x → S x) ∧
  ∀ T, mark T → (∀ x, A x → T x) → ∀ x, S x → T x

theorem monotone {A B S T : α → Prop} (sub : ∀ x, A x → B x)
    (a : First mark A S) (b : First mark B T) : ∀ x, S x → T x :=
  a.2.2 T b.1 fun x h => b.2.1 x (sub x h)

/-- Exporting an outsider through intermediate groups preserves its mark. -/
theorem exportMark {A S : α → Prop} {y : α} (hy : A y)
    (first : First mark (· = y) S) (inside : ∀ x, A x → S x) :
    First mark A S := by
  refine ⟨first.1, inside, fun T h t => first.2.2 T h ?_⟩
  rintro _ rfl
  exact t _ hy

def Straddles (P : Nat → Prop) (cut : Nat) : Prop :=
  (∃ a, P a ∧ a ≤ cut) ∧ ∃ b, P b ∧ cut < b

theorem uniquePack {P Q : Nat → Prop} {cut : Nat}
    (sorted : ∀ a b, P a → Q b → a ≤ b)
    (p : Straddles P cut) (q : Straddles Q cut) : False := by
  obtain ⟨b,hb,big⟩ := p.2
  obtain ⟨a,ha,small⟩ := q.1
  have := sorted b a hb ha
  omega

/-- A whole route of successive repackings. The cut can grow for
winners. For exported outsiders the same cut works all the way. -/
inductive Route (side : Nat → Nat → Prop) : Nat → Nat → Prop
  | start {x p} (h : side x p) : Route side x p
  | move {x p y q} (prev : Route side x p) (stable : ∀ z, side z p → side z q)
      (pack : Nat → Prop) (old : pack x) (next : pack y)
      (safe : ¬ Straddles pack q) : Route side y q

theorem preserves {side : Nat → Nat → Prop}
    (polarity : side = (· ≤ ·) ∨ side = (· > ·))
    {x p} (route : Route side x p) : side x p := by
  induction route with
  | start h => exact h
  | @move x p y q _ stable pack old next safe ih =>
    have good := stable x ih
    rcases polarity with rfl | rfl
    · exact Nat.le_of_not_gt fun h => safe ⟨⟨x,old,good⟩,y,next,h⟩
    · exact Nat.lt_of_not_ge fun h => safe ⟨⟨y,next,h⟩,x,old,good⟩

variable {cert : Nat → Nat → Prop} {kept : Nat → Prop}

/-- A hit or an unboosted miss. Gap boundaries use one-based chain
positions. Only boundaries actually tested can supply links. -/
def Good (cert : Nat → Nat → Prop) (kept : Nat → Prop) (x p : Nat) : Prop :=
  kept x ∨ ∃ (c : Nat → Nat) (i h t : Nat),
    (x ≤ p → i ≤ h) ∧ (p < x → h ≤ i) ∧
    (∀ l, 0 < l → l ≤ h → c l ≤ p) ∧
    (∀ l, h < l → l ≤ i → p < c l) ∧
    ((i < t ∧ t ≤ h ∧ kept (c t) ∧ cert x (c t)) ∨
     (h ≤ t ∧ t < i ∧ kept (c (t+1)) ∧ cert (c (t+1)) x))

theorem links (refl : ∀ a, cert a a) {x p} (g : Good cert kept x p) :
    (x ≤ p → ∃ a, kept a ∧ cert x a ∧ a ≤ p) ∧
    (p < x → ∃ d, kept d ∧ cert d x ∧ p < d) := by
  rcases g with hit | ⟨c,i,h,t,lo,hi,left,right,test⟩
  · exact ⟨fun k => ⟨x,hit,refl x,k⟩,fun k => ⟨x,hit,refl x,k⟩⟩
  rcases test with ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩
  · exact ⟨fun _ => ⟨_,w,z,left t (by omega) v⟩,fun k => by have := hi k; omega⟩
  · exact ⟨fun k => by have := lo k; omega,
      fun _ => ⟨_,w,z,right (t+1) (by omega) (by omega)⟩⟩

/-- The two records may come from different restarts. Only the final
chain and the comparison transcript are shared. -/
theorem certify (refl : ∀ a, cert a a)
    (trans : ∀ {x y z}, cert x y → cert y z → cert x z)
    (chain : ∀ u v, kept u → kept v → u < v → cert u v)
    {b a p q d y : Nat} (ba : cert b a) (dy : cert d y)
    (upper : Route (· ≤ ·) a p) (lower : Route (· > ·) d q)
    (order : p ≤ q) (ga : Good cert kept a p) (gd : Good cert kept d q) :
    cert b y := by
  obtain ⟨u,ku,au,up⟩ := (links refl ga).1 (preserves (.inl rfl) upper)
  obtain ⟨v,kv,vd,qv⟩ := (links refl gd).2 (preserves (.inr rfl) lower)
  exact trans (trans ba au) (trans (chain u v ku kv (by omega)) (trans vd dy))

end LinearMatroid.TreePrices
