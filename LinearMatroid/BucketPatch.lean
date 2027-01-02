import LinearMatroid.Cover

/-! Restore hidden comparisons by reordering exceptional price buckets. -/
namespace LinearMatroid.BucketPatch
variable {α : Type}
abbrev Rel (α : Type) := α → α → Prop

structure Strict (p : Rel α) : Prop where
  ir : ∀ x, ¬p x x
  tr : ∀ x y z, p x y → p y z → p x z
  cmp : ∀ x y, x ≠ y → p x y ∨ p y x

def Grid (b : α → Nat) (p : Rel α) := ∀ x y, p x y → b x ≤ b y

def patch (b : α → Nat) (bad : Nat → Prop) (p q : Rel α) : Rel α :=
  fun x y => (bad (b x) ∧ p x y) ∨ (¬bad (b x) ∧ q x y)

theorem cross {b : α → Nat} {p : Rel α} (s : Strict p) (g : Grid b p)
    (x y : α) (h : b x < b y) : p x y := by
  have ne : x ≠ y := fun e => by subst y; omega
  exact (s.cmp x y ne).resolve_right (fun a => by have := g y x a; omega)

variable {p q : Rel α} {b : α → Nat}

theorem ordered (sp : Strict p) (sq : Strict q) (gp : Grid b p) (gq : Grid b q)
    (bad : Nat → Prop) : Strict (patch b bad p q) := by
  have up (x y : α) (h : b x < b y) : patch b bad p q x y := by
    have := cross sp gp x y h
    have := cross sq gq x y h
    unfold patch
    grind
  have mono : Grid b (patch b bad p q) := by
    intro x y a
    exact a.elim (fun h => gp x y h.2) (fun h => gq x y h.2)
  constructor
  · intro x
    have := sp.ir x
    have := sq.ir x
    unfold patch
    grind
  · intro x y z a c
    have := mono x y a
    have := mono y z c
    by_cases h : b x < b z
    · exact up x z h
    have eq : b x = b y := by omega
    have := sp.tr x y z
    have := sq.tr x y z
    unfold patch at *
    grind
  · intro x y ne
    by_cases h : b x = b y
    · have := sp.cmp x y ne
      have := sq.cmp x y ne
      unfold patch
      grind
    rcases Nat.lt_or_gt_of_ne h with a | a
    · exact .inl (up x y a)
    · exact .inr (up y x a)

def gains (M : Rank α) (p : Rel α) (A : Mask α) (x : α) :=
  let S := fun y => A y ∧ p y x
  M.r S < M.r (add x S)

def Extends (u p : Rel α) := ∀ x y, u x y → p x y

/-- P is the actual order and q an arbitrary public extension.
The hidden arcs h only matter within marked buckets. -/
theorem transfer (M Q : Rank α) (X : Mask α) (bad : Nat → Prop)
    (u h : Rel α) (sp : Strict p) (sq : Strict q) (gp : Grid b p) (gq : Grid b q)
    (pu : Extends u p) (qu : Extends u q) (ph : Extends h p)
    (touch : ∀ x y, h x y → b x = b y → bad (b x))
    (sound : ∀ w, Strict w → Extends u w → Extends h w →
      ∀ x, X x → gains M w allItems x → gains Q w X x)
    (x : α) (hx : X x) (clean : ¬bad (b x)) (win : gains M q allItems x) :
    gains Q q (fun y => X y ∧ ¬bad (b y)) x := by
  let w := patch b bad p q
  have pub : Extends u w := by
    intro i j e
    have := pu i j e
    have := qu i j e
    unfold w patch
    grind
  have hidden : Extends h w := by
    intro i j e
    have a := ph i j e
    by_cases f : bad (b i)
    · exact .inl ⟨f,a⟩
    have := gp i j a
    have ne : b i ≠ b j := fun eq => f (touch i j e eq)
    exact .inr ⟨f,cross sq gq i j (by omega)⟩
  have same (y : α) : w y x ↔ q y x := by
    by_cases f : bad (b y)
    · have ne : b y ≠ b x := fun eq => clean (eq ▸ f)
      have a : p y x → q y x := fun e => cross sq gq y x (by have := gp y x e; omega)
      have c : q y x → p y x := fun e => cross sp gp y x (by have := gq y x e; omega)
      simp [w,patch,f,show p y x ↔ q y x from ⟨a,c⟩]
    simp [w,patch,f]
  have orig : gains M w allItems x := by simpa only [gains,same] using win
  have out := sound w (ordered sp sq gp gq bad) pub hidden x hx orig
  exact Rank.smaller (fun y t => ⟨t.1.1,(same y).mpr t.2⟩) out

/-- The difference from a witness with extra information is paid
by the smaller of the rank and corank allowances. -/
theorem gap (a b n r x k score : Rat) (ha : 0 ≤ a) (hb : a ≤ b)
    (nonneg : 0 ≤ k) (miss : x-k ≤ n-r)
    (empty : 0 ≤ score) (full : a*n-b*r ≤ score) :
    a*x-b*k-score ≤ a*(n-r) ∧ a*x-b*k-score ≤ (b-a)*r := by
  have := Rat.mul_le_mul_of_nonneg_left miss ha
  have := Rat.mul_le_mul_of_nonneg_right hb nonneg
  grind

theorem gainsFromScore (r x k err : Rat)
    (balance : err ≤ r+2*k-x) (score : 454/1000*r ≤ x-2*k) :
    err ≤ 273/1000*(2*r) := by grind

end LinearMatroid.BucketPatch
