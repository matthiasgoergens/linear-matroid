import LinearMatroid.SplitWidth

/-! Directed chain variation contracts under partial minimisation of two
submodular tables. No submodularity of the potential is needed. -/
namespace LinearMatroid.ProjectedVariation
open SplitWidth
variable {α β : Type}

inductive Walk (h : Mask α → Int) : Mask α → Nat → Prop
  | start (x) : Walk h x 0
  | step {x y n} : Walk h x n → le x y → Walk h y (n + (h y - h x).toNat)

def Cap (h : Mask α → Int) (k : Nat) :=
  ∀ x n, Walk h x n → n ≤ k

structure Budget (h p : Mask α → Int) (k : Nat) : Prop where
  bounds : ∀ x, 0 ≤ p x ∧ p x ≤ k
  up : ∀ x y, le x y → p x ≤ p y
  rest : ∀ x y, le x y → p x - h x ≤ p y - h y

theorem sound {h p : Mask α → Int} {k : Nat} (b : Budget h p k) : Cap h k := by
  intro x n e
  suffices (n : Int) ≤ p x by have := b.bounds x; omega
  induction e with
  | start x => simpa using (b.bounds x).1
  | @step x y n _ s ih =>
    have := b.up x y s
    have := b.rest x y s
    omega

private theorem largest (P : Nat → Prop) (z : P 0) (n : Nat) :
    ∃ j, P j ∧ ∀ i, P i → i ≤ n → i ≤ j := by
  induction n with
  | zero => exact ⟨0,z,fun _ _ h => h⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨_,h,fun _ _ e => e⟩
    obtain ⟨j,a,b⟩ := ih
    refine ⟨_,a,fun i e f => b i e ?_⟩
    have : i ≠ n+1 := fun eq => h (eq ▸ e)
    omega

theorem complete {h : Mask α → Int} {k : Nat} (b : Cap h k) :
    ∃ p, Budget h p k := by
  have best (x) : ∃ j, Walk h x j ∧ ∀ i, Walk h x i → i ≤ j := by
    obtain ⟨j,a,c⟩ := largest (Walk h x) (.start x) k
    exact ⟨j,a,fun i e => c i e (b _ _ e)⟩
  let p x := Classical.choose (best x)
  have spec (x) : Walk h x (p x) ∧ ∀ i, Walk h x i → i ≤ p x :=
    Classical.choose_spec (best x)
  refine ⟨fun x => (p x : Int), ?_, ?_, ?_⟩
  · intro x; have := b _ _ (spec x).1; omega
  · intro x y s; have := (spec y).2 _ (.step (spec x).1 s); omega
  · intro x y s; have := (spec y).2 _ (.step (spec x).1 s); omega

def Joint (f : Mask α → Mask β → Int) :=
  ∀ x y, le x y → ∀ a b, f x (meet a b) + f y (join a b) ≤ f x a + f y b

/-- Only the mixed squares between successive visible inputs are required. -/
theorem transfer (f g p : Mask α → Mask β → Int) (F G T : Mask α → Int)
    (k : Nat) (sf : Joint f) (sg : Joint g)
    (of' : ∀ x, Opt (f x) (F x)) (og : ∀ x, Opt (g x) (G x))
    (ot : ∀ x, Opt (fun a => f x a + p x a) (T x))
    (bd : ∀ x a, 0 ≤ p x a ∧ p x a ≤ k)
    (inc : ∀ x y, le x y → ∀ a b, le a b → p x a ≤ p y b)
    (other : ∀ x y, le x y → ∀ a b, le a b →
      p x a - (g x a - f x a) ≤ p y b - (g y b - f y b)) :
    Budget (fun x => G x - F x) (fun x => T x - F x) k := by
  constructor
  · intro x
    obtain ⟨a,e⟩ := (of' x).1
    obtain ⟨b,h⟩ := (ot x).1
    have := (of' x).2 b
    have := (ot x).2 a
    have := bd x a
    have := bd x b
    simp only [] at *
    omega
  · intro x y s
    exact SplitWidth.up ⟨f x,f y,sf x y s⟩ (p x) (p y)
      (inc x y s) (of' x) (of' y) (ot x) (ot y)
  · intro x y s
    let q := fun x a => p x a - (g x a - f x a)
    have oq (z) : Opt (fun a => g z a + q z a) (T z) := by
      rw [show (fun a => g z a + q z a) = (fun a => f z a + p z a) by
        funext a; unfold q; omega]
      exact ot z
    have := SplitWidth.up ⟨g x,g y,sg x y s⟩ (q x) (q y)
      (other x y s) (og x) (og y) (oq x) (oq y)
    omega

/-- The local cost difference may be read through any monotone substitution,
including repeated or tied arguments. The hidden domain has attained minima. -/
theorem contract {γ : Type} (h : Mask γ → Int) (k : Nat) (cap : Cap h k)
    (u : Mask α → Mask β → Mask γ)
    (mono : ∀ x y, le x y → ∀ a b, le a b → le (u x a) (u y b))
    (finiteMin : ∀ c : Mask β → Int, ∃ m, Opt c m)
    (f g : Mask α → Mask β → Int) (F G : Mask α → Int)
    (diff : ∀ x a, g x a - f x a = h (u x a))
    (sf : Joint f) (sg : Joint g)
    (of' : ∀ x, Opt (f x) (F x)) (og : ∀ x, Opt (g x) (G x)) :
    Cap (fun x => G x - F x) k := by
  obtain ⟨p,b⟩ := complete cap
  let t x := finiteMin (fun a => f x a + p (u x a))
  apply sound
  apply transfer f g (fun x a => p (u x a)) F G (fun x => Classical.choose (t x))
    k sf sg of' og (fun x => Classical.choose_spec (t x))
  · exact fun x a => b.bounds _
  · exact fun x y s a c l => b.up _ _ (mono x y s a c l)
  · intro x y s a c l
    rw [diff,diff]
    exact b.rest _ _ (mono x y s a c l)

end LinearMatroid.ProjectedVariation

namespace LinearMatroid.ProjectedVariation
open SplitWidth
variable {α : Type}

/-- Directed distance adds over local edits, even with different signs. -/
theorem triangle (f g h : Mask α → Int) {k m : Nat}
    (u : Cap (fun x => g x - f x) k) (v : Cap (fun x => h x - g x) m) :
    Cap (fun x => h x - f x) (k+m) := by
  obtain ⟨p,b⟩ := complete u
  obtain ⟨q,c⟩ := complete v
  apply sound (p := fun x => p x + q x)
  constructor
  · intro x; have := b.bounds x; have := c.bounds x; omega
  · intro x y e; have := b.up x y e; have := c.up x y e; omega
  · intro x y e; have := b.rest x y e; have := c.rest x y e; omega

/-- Two diagonal inputs using the same minimising message. The crossed
inputs can always reuse it. Here k bounds each absolute rank error. -/
theorem collision (a b c d l r s t k : Int)
    (diag₁ : l+r ≤ a+k) (diag₂ : s+t ≤ b+k)
    (off₁ : c ≤ l+t+k) (off₂ : d ≤ s+r+k) :
    c+d-a-b ≤ 4*k := by omega

end LinearMatroid.ProjectedVariation
