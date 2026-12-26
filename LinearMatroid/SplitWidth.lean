import LinearMatroid.Freeze

/-! A single separator bit inside a joint submodular minimisation.
The old minimising bits need not stay optimal for either pinned choice.
All costs include the other tables. See SPLIT_WIDTH.md. -/
namespace LinearMatroid.SplitWidth
variable {α : Type}

def le (x y : α → Prop) := ∀ i, x i → y i
def meet (x y : α → Prop) := fun i => x i ∧ y i
def join (x y : α → Prop) := fun i => x i ∨ y i

/-- Costs at two nested prefixes, before minimising the shared old bits. -/
structure Step (α : Type) where
  f : (α → Prop) → Int
  g : (α → Prop) → Int
  sub : ∀ x y, f (meet x y) + g (join x y) ≤ f x + g y

def Opt (f : (α → Prop) → Int) (c : Int) :=
  (∃ x, f x = c) ∧ ∀ y, c ≤ f y

/-- The empty-side penalty keeps increasing after minimisation. -/
theorem up (s : Step α) (p q : (α → Prop) → Int)
    (mono : ∀ x y, le x y → p x ≤ q y)
    {a b c d : Int} (oa : Opt s.f a) (ob : Opt s.g b)
    (oc : Opt (fun x => s.f x + p x) c) (od : Opt (fun x => s.g x + q x) d) :
    c-a ≤ d-b := by
  obtain ⟨x,h⟩ := oa.1
  obtain ⟨y,k⟩ := od.1
  have := s.sub x y
  have := mono (meet x y) y (fun _ t => t.2)
  have := oc.2 (meet x y)
  have := ob.2 (join x y)
  simp only [] at *; omega

/-- The full-side penalty keeps decreasing after minimisation. -/
theorem down (s : Step α) (p q : (α → Prop) → Int)
    (mono : ∀ x y, le x y → q y ≤ p x)
    {a b c d : Int} (oa : Opt s.f a) (ob : Opt s.g b)
    (oc : Opt (fun x => s.f x + p x) c) (od : Opt (fun x => s.g x + q x) d) :
    d-b ≤ c-a := by
  obtain ⟨x,h⟩ := oc.1
  obtain ⟨y,k⟩ := ob.1
  have := s.sub x y
  have := mono x (join x y) (fun _ t => Or.inl t)
  have := oa.2 (meet x y)
  have := od.2 (join x y)
  simp only [] at *; omega

theorem bound (f p q : (α → Prop) → Int)
    {a b c w : Int} (oa : Opt f a)
    (ob : Opt (fun x => f x + p x) b) (oc : Opt (fun x => f x + q x) c)
    (h : ∀ x, 0 ≤ p x ∧ 0 ≤ q x ∧ min (p x) (q x) ≤ w) :
    0 ≤ min b c - a ∧ min b c - a ≤ w := by
  obtain ⟨x,hx⟩ := oa.1
  obtain ⟨y,hy⟩ := ob.1
  obtain ⟨z,hz⟩ := oc.1
  have := h x
  have := h y
  have := h z
  have := ob.2 x
  have := oc.2 x
  have := oa.2 y
  have := oa.2 z
  simp only [] at *; omega

/-- Both pinned excesses, in increasing prefix order. -/
structure Trace where
  lo : Nat → Int
  hi : Nat → Int
  up : ∀ i, lo i ≤ lo (i+1)
  down : ∀ i, hi (i+1) ≤ hi i

def Trace.gap (t : Trace) (i : Nat) := min (t.lo i) (t.hi i)

def variation (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => variation f n + max (f (n+1) - f n) (f n - f (n+1))

/-- Exact variation including both endpoints. -/
theorem peak (t : Trace) (n : Nat) :
    ∃ i, i ≤ n ∧ (∀ j, j ≤ n → t.gap j ≤ t.gap i) ∧
    variation t.gap n + t.gap 0 + t.gap n = 2 * t.gap i ∧
    (t.lo n ≤ t.hi n → t.gap i = t.gap n) := by
  induction n with
  | zero =>
    refine ⟨0,(Nat.le_refl _),?_,?_,by simp⟩
    · intro j h; simp [show j = 0 by omega]
    · rw [variation]; omega
  | succ n ih =>
    obtain ⟨i,hi,top,eq,active⟩ := ih
    have a := top n (Nat.le_refl _)
    have b := t.up n
    have c := t.down n
    have gain : t.gap n < t.gap (n+1) → t.gap i = t.gap n := by
      intro h; apply active; unfold Trace.gap at h; omega
    rw [variation]
    by_cases e : t.gap i ≤ t.gap (n+1)
    · refine ⟨n+1,(Nat.le_refl _),?_,by omega,by simp⟩
      intro j hj
      by_cases k : j = n+1
      · rw [k]; exact Int.le_refl _
      · exact Int.le_trans (top j (by omega)) e
    · refine ⟨i,by omega,?_,by omega,?_⟩
      · intro j hj
        by_cases k : j = n+1
        · rw [k]; omega
        · exact top j (by omega)
      · intro r
        have := active (by omega)
        unfold Trace.gap at *
        omega

theorem charge (t : Trace) (n : Nat) (w : Int)
    (h : ∀ j, j ≤ n → t.gap j ≤ w)
    (start : t.gap 0 = 0) (finish : t.gap n = 0) :
    variation t.gap n ≤ 2*w := by
  obtain ⟨i,hi,_,e,_⟩ := peak t n
  have := h i hi
  omega

end LinearMatroid.SplitWidth

namespace LinearMatroid.SplitWidth
variable {α : Type}

def overlap (M : Rank α) (X Y : Mask α) : Int :=
  (M.r X : Int) + M.r Y - M.r (Freeze.join X Y)

def residual (M : Rank α) (A B P : Mask α) : Int :=
  (M.r (Freeze.join A P) : Int) + M.r (Freeze.join B P) -
  M.r (Freeze.join A B) - M.r P

theorem moreLeft (M : Rank α) (xs : List α) (all : ∀ i, i ∈ xs)
    {X U : Mask α} (a : Sub X U) (Y : Mask α) :
    overlap M X Y ≤ overlap M U Y := by
  have := Freeze.dr M xs all a Y
  unfold overlap
  omega

theorem more (M : Rank α) (xs : List α) (all : ∀ i, i ∈ xs)
    {X U Y V : Mask α} (a : Sub X U) (b : Sub Y V) :
    overlap M X Y ≤ overlap M U V := by
  have left := moreLeft M xs all a Y
  have right := moreLeft M xs all b U
  unfold overlap at *
  have comm (Z : Mask α) : Freeze.join Z U = Freeze.join U Z := by
    funext i; simp [Freeze.join,or_comm]
  rw [comm Y,comm V] at right
  omega

theorem lessLeft (M : Rank α) (xs : List α) (all : ∀ i, i ∈ xs)
    {X U : Mask α} (a : Sub X U) (Y A B : Mask α)
    (inside : Sub U A) :
    residual M A B (Freeze.join U Y) ≤ residual M A B (Freeze.join X Y) := by
  have H : Sub (Freeze.join X Y) (Freeze.join U Y) :=
    fun i z => Or.imp (a i) id z
  have t := Freeze.dr M xs all H B
  have eq : Freeze.join A (Freeze.join U Y) = Freeze.join A (Freeze.join X Y) := by
    funext i; simp only [Freeze.join]; unfold Sub at *; grind
  have comm (Z : Mask α) : Freeze.join Z B = Freeze.join B Z := by
    funext i; simp [Freeze.join,or_comm]
  rw [comm,comm (Freeze.join X Y)] at t
  unfold residual
  rw [eq]
  omega

theorem less (M : Rank α) (xs : List α) (all : ∀ i, i ∈ xs)
    {X U Y V : Mask α} (a : Sub X U) (b : Sub Y V) (A B : Mask α)
    (l : Sub U A) (r : Sub V B) :
    residual M A B (Freeze.join U V) ≤ residual M A B (Freeze.join X Y) := by
  have left := lessLeft M xs all a Y A B l
  have right := lessLeft M xs all b U B A r
  have comm (Z W : Mask α) : Freeze.join Z W = Freeze.join W Z := by
    funext i; simp [Freeze.join,or_comm]
  unfold residual at *
  rw [comm V U,comm Y U,comm B A] at right
  omega

end LinearMatroid.SplitWidth
