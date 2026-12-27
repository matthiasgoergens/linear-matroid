import LinearMatroid.ExchangeCover

/-! One matching of reversed possible exchanges saturates both types of error. -/
namespace LinearMatroid.ExchangeSaturation
open InversionMatch SwapComponents ExchangeCover
variable {α : Type} {M : Rank α} {p q : Order α} {R : α → α → Prop}
  {x y z : α}

def extra (M : Rank α) (p q : Order α) (x : α) := win M p x ∧ ¬win M q x

def meet (p q : Order α) (i j : Nat) : Mask α := fun a => p.pos a < i ∧ q.pos a < j

def raises (M : Rank α) (x : α) (S : Mask α) := M.r S < M.r (add x S)

def meetDot (M : Rank α) (p q : Order α) (x y : α) :=
  let S := meet p q (p.pos y) (q.pos x)
  p.pos x < p.pos y ∧ q.pos y < q.pos x ∧ raises M x S ∧ ¬raises M x (add y S)

theorem stepMeet (a : q.pos y < q.pos x) :
    meet p q (p.pos y + 1) (q.pos x) = add y (meet p q (p.pos y) (q.pos x)) := by
  funext t
  have eq : t = y ↔ p.pos t = p.pos y := ⟨fun h => h ▸ rfl, fun h => p.inj h⟩
  apply propext
  unfold meet add
  grind

theorem existsMeet (h : extra M p q x) : ∃ y, meetDot M p q x y := by
  have stop : ¬ raises M x (meet p q p.size (q.pos x)) := by
    have eq : meet p q p.size (q.pos x) = fun a => q.pos a < q.pos x := by
      funext a; simp [meet,p.bound]
    rw [eq]; exact h.2
  suffices ∀ i, ¬raises M x (meet p q i (q.pos x)) → ∃ y, meetDot M p q x y from
    this _ stop
  have bigAt (i : Nat) (no : ¬raises M x (meet p q i (q.pos x))) : p.pos x + 1 < i := by
    apply Classical.byContradiction
    intro u
    apply no
    apply Rank.smaller _ h.1
    intro t a
    have ne : p.pos t ≠ p.pos x := fun e => by
      have := p.inj e
      subst t; exact Nat.lt_irrefl _ a.2
    change p.pos t < p.pos x
    unfold meet at a
    omega
  intro i no
  have big := bigAt i no
  clear stop
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases yes : raises M x (meet p q i (q.pos x))
    · by_cases e : ∃ y, p.pos y = i ∧ q.pos y < q.pos x
      · obtain ⟨y,rfl,a⟩ := e
        rw [stepMeet a] at no
        exact ⟨y,by omega,a,yes,no⟩
      · have eq : meet p q (i+1) (q.pos x) = meet p q i (q.pos x) := by
          funext t; apply propext; unfold meet; grind
        rw [eq] at no
        exact False.elim (no yes)
    · exact ih yes (bigAt i yes)

theorem flip (d : meetDot M p q x y) : meetDot M q p y x := by
  obtain ⟨a,b,u,v⟩ := d
  have eq : meet q p (q.pos x) (p.pos y) = meet p q (p.pos y) (q.pos x) := by
    funext t; exact propext and_comm
  let S := meet p q (p.pos y) (q.pos x)
  have comm : add y (add x S) = add x (add y S) := by funext t; simp [add,or_left_comm]
  have := M.step y S
  have h := M.step y (add x S)
  rw [comm] at h
  refine ⟨b,a,?_⟩
  rw [eq]
  unfold raises at *
  rw [comm]
  unfold S at *
  omega

theorem single (d : meetDot M p q x y) (e : meetDot M p q x z) : y = z := by
  have le {u v : α} (a : meetDot M p q x u) (b : meetDot M p q x v) :
      p.pos v ≤ p.pos u := by
    apply Nat.le_of_not_gt
    intro lt
    apply a.2.2.2
    apply Rank.smaller _ b.2.2.1
    intro t ht
    rcases ht with rfl|ht
    · exact ⟨lt,a.2.1⟩
    · exact ⟨Nat.lt_trans ht.1 lt,ht.2⟩
  exact p.inj (Nat.le_antisymm (le e d) (le d e))

theorem legal (hp : respects R p) (hq : respects R q) (h : extra M p q x)
    (d : meetDot M p q x y) : crossing M R p q x y := by
  obtain ⟨a,b,u,v⟩ := d
  refine ⟨h.1,?_,⟨fun e => by subst x; omega,meet p q (p.pos y) (q.pos x),
    ?_,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩,a,b⟩
  · intro w
    apply (flip (show meetDot M p q x y from ⟨a,b,u,v⟩)).2.2.2
    apply Rank.smaller _ w
    intro t ht
    rcases ht with rfl|ht
    · exact a
    · exact ht.2
  · exact fun i j e t => ⟨Nat.lt_trans (hp i j e) t.1,Nat.lt_trans (hq i j e) t.2⟩
  · unfold meet; omega
  · exact fun t e => ⟨Nat.lt_trans (hp t x e) a,hq t x e⟩
  · unfold meet; omega
  · exact fun t e => ⟨hp t y e,Nat.lt_trans (hq t y e) b⟩
  · unfold raises at *; omega


/-- Red covers every false positive. Blue covers every missed winner. -/
def red (M : Rank α) (p q : Order α) (x y : α) :=
  extra M p q x ∧ meetDot M p q x y

def blue (M : Rank α) (p q : Order α) (x y : α) :=
  extra M q p y ∧ dot M p q x y

/-- Switch to red along alternating paths starting at blue-free rows. -/
inductive useRed (M : Rank α) (p q : Order α) : α → Prop
  | start {x : α} : (∀ y, ¬blue M p q x y) → useRed M p q x
  | next {x y z : α} : useRed M p q x → red M p q x y → blue M p q z y → useRed M p q z

def pair (M : Rank α) (p q : Order α) (x y : α) :=
  (useRed M p q x ∧ red M p q x y) ∨ (¬useRed M p q x ∧ blue M p q x y)

theorem row (a : pair M p q x y) (b : pair M p q x z) : y = z := by
  rcases a with ⟨u,h⟩|⟨u,h⟩ <;> rcases b with ⟨v,k⟩|⟨v,k⟩
  · exact single h.2 k.2
  · exact False.elim (v u)
  · exact False.elim (u v)
  · exact unique h.2 k.2

theorem column (a : pair M p q x y) (b : pair M p q z y) : x = z := by
  rcases a with ⟨u,h⟩|⟨u,h⟩ <;> rcases b with ⟨v,k⟩|⟨v,k⟩
  · exact single (flip h.2) (flip k.2)
  · exact False.elim (v (.next u h k))
  · exact False.elim (u (.next v k h))
  · exact unique (transpose h.2) (transpose k.2)

theorem left (h : extra M p q x) : ∃ y, pair M p q x y := by
  by_cases u : useRed M p q x
  · obtain ⟨y,d⟩ := existsMeet h
    exact ⟨y,.inl ⟨u,h,d⟩⟩
  · apply Classical.byContradiction
    intro none
    exact u (.start fun y b => none ⟨y,.inr ⟨u,b⟩⟩)

theorem right (h : extra M q p y) : ∃ x, pair M p q x y := by
  obtain ⟨x,d⟩ := existsDot h.1 p
  have b : blue M p q x y := ⟨h,transpose d⟩
  by_cases u : useRed M p q x
  · cases u with
    | start n => exact False.elim (n y b)
    | @next z t _ v a c =>
      have : t = y := unique c.2 b.2
      subst t
      exact ⟨z,.inl ⟨v,a⟩⟩
  · exact ⟨x,.inr ⟨u,b⟩⟩

theorem sound (hp : respects R p) (hq : respects R q) (a : pair M p q x y) :
    crossing M R p q x y ∧ (extra M p q x ∨ extra M q p y) := by
  rcases a with ⟨_,h,d⟩|⟨_,h,d⟩
  · exact ⟨legal hp hq h d,.inl h⟩
  · have w := source d
    have ne : x ≠ y := fun e => h.2 (e ▸ w)
    exact ⟨⟨w,h.2,square hp hq d ne⟩,.inr h⟩

end LinearMatroid.ExchangeSaturation

namespace LinearMatroid.ExchangeSaturation
open InversionMatch SwapComponents ExchangeCover
variable {α : Type} {M : Rank α} {q : Order α} {R : α → α → Prop}

/-- Assign the increasing score as primary key, keeping p to break ties. -/
def refineOrder (p : Order α) (score : α → Nat) (limit : Nat)
    (cap : ∀ i, score i < limit) : Order α where
  pos i := score i * p.size + p.pos i
  size := limit * p.size
  bound i := by
    have a := Nat.mul_le_mul_right p.size (cap i)
    rw [Nat.succ_mul] at a
    have := p.bound i
    omega
  inj := by
    intro i j eq
    have a := p.bound i
    have b := p.bound j
    rcases Nat.lt_trichotomy (score i) (score j) with lt|same|gt
    · have u := Nat.mul_le_mul_right p.size lt
      rw [Nat.succ_mul] at u
      omega
    · rw [same] at eq
      exact p.inj (by omega)
    · have u := Nat.mul_le_mul_right p.size gt
      rw [Nat.succ_mul] at u
      omega

/-- A different compatible prediction order can be used for each
target set. F includes every precedence needed for the predicted basis.
The score is zero or the last target ancestor's true position plus one. -/
theorem targets (F : α → α → Prop) (p : Order α) (hp : respects F p)
    (hq : respects R q) (sub : ∀ x y, R x y → F x y)
    (fixed : ∀ t, respects F t → ∀ x, win M t x ↔ win M p x)
    (S : Mask α) (score : α → Nat)
    (hi : ∀ x, S x → q.pos x < score x)
    (attain : ∀ y, 0 < score y →
      ∃ z, S z ∧ (z = y ∨ F z y) ∧ score y = q.pos z + 1)
    (mono : ∀ x y, F x y → score x ≤ score y) :
    ∃ L : α → α → Prop,
      (∀ x, S x → extra M p q x → ∃ y, L x y) ∧
      (∀ x z y, L x y → L z y → x = z) ∧
      ∀ x y, L x y → S x ∧ extra M p q x ∧ ¬win M p y ∧ edge M R x y ∧
        q.pos y < q.pos x ∧ ∃ z, S z ∧ F z y ∧ q.pos x ≤ q.pos z := by
  have cap (i : α) : score i < q.size+1 := by
    by_cases a : 0 < score i
    · obtain ⟨z,_,_,eq⟩ := attain i a
      have := q.bound z
      omega
    · omega
  let t := refineOrder p score _ cap
  have ht : respects F t := by
    intro i j e
    have a := Nat.mul_le_mul_right p.size (mono i j e)
    exact Nat.add_lt_add_of_le_of_lt a (hp i j e)
  have he := fixed t ht
  refine ⟨fun x y => S x ∧ extra M p q x ∧ meetDot M t q x y,?_,?_,?_⟩
  · intro x sx h
    obtain ⟨y,d⟩ := existsMeet (show extra M t q x from ⟨(he x).mpr h.1,h.2⟩)
    exact ⟨y,sx,h,d⟩
  · exact fun _ _ _ a b => single (flip a.2.2) (flip b.2.2)
  · rintro x y ⟨sx,h,d⟩
    have tr : respects R t := fun i j e => ht i j (sub i j e)
    obtain ⟨_,no,g,lt,rev⟩ := legal tr hq ⟨(he x).mpr h.1,h.2⟩ d
    have le : score x ≤ score y := by
      apply Nat.le_of_not_gt
      intro v
      have a := Nat.mul_le_mul_right p.size v
      rw [Nat.succ_mul] at a
      change score x * p.size + p.pos x < score y * p.size + p.pos y at lt
      have := p.bound y
      omega
    have := hi x sx
    obtain ⟨z,sz,e,eq⟩ := attain y (by omega)
    refine ⟨sx,h,fun v => no ((he y).mpr v),g,rev,z,sz,?_,by omega⟩
    rcases e with rfl|e
    · omega
    · exact e

end LinearMatroid.ExchangeSaturation
