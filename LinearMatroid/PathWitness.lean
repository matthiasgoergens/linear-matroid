import LinearMatroid.Cover

/-! Turning conditional reports into short proofs. Each predicate C is
the connectivity of one terminal pair in a set of active labels. -/
namespace LinearMatroid.PathWitness
variable {α : Type}

def upper (P : α → α → Prop) (A : Mask α) :=
  ∀ a b, A a → P a b → A b

def hull (P : α → α → Prop) (A : Mask α) : Mask α :=
  fun b => ∃ a, A a ∧ P a b

def outside (A : Mask α) : Mask α := fun a => ¬ A a

def remove (A : Mask α) (x : α) : Mask α := fun a => A a ∧ a ≠ x

def jump (M : Rank α) (A : Mask α) (x : α) :=
  M.r (outside A) < M.r (add x (outside A))

/-- One suffix of the actual order. -/
def ready (P : α → α → Prop) (A : Mask α) (x : α) :=
  upper P A ∧ A x ∧ ∀ a, A a → P a x → a = x

/-- Soundness is required only on extensions of P. -/
def sound (M : Rank α) (P : α → α → Prop) (C : Mask α → Prop) :=
  ∀ A x, ready P A x → C A → ¬ C (remove A x) → jump M A x

/-- Keep only the actual path labels W and their known successors.
Even if the graph has alternative routes, deleting x still disconnects
this pair on the smaller suffix. Every completion keeping W in play
therefore selects x by diminishing returns. -/
theorem certify {M : Rank α} {P : α → α → Prop} {C : Mask α → Prop}
    (refl : ∀ a, P a a) (trans : ∀ a b c, P a b → P b c → P a c)
    (mono : ∀ A B, Sub A B → C A → C B) (ok : sound M P C)
    {A W B : Mask α} {x : α} (actual : ready P A x)
    (cut : ¬ C (remove A x)) (path : C W) (inside : Sub W A)
    (test : Sub W B) (closed : upper P B) : jump M B x := by
  have inc : Sub W (hull P W) := fun a h => ⟨a,h,refl a⟩
  have small : Sub (hull P W) A := by
    rintro a ⟨z,h,e⟩
    exact actual.1 z a (inside z h) e
  have hx : W x := by
    apply Classical.byContradiction
    intro no
    exact cut (mono W _ (fun a h => ⟨inside a h,fun e => no (e ▸ h)⟩) path)
  have good : ready P (hull P W) x := by
    refine ⟨?_,inc x hx,fun a h => actual.2.2 a (small a h)⟩
    rintro a b ⟨z,h,e⟩ f
    exact ⟨z,h,trans z a b e f⟩
  have sep : ¬ C (remove (hull P W) x) :=
    fun h => cut (mono _ _ (fun a p => ⟨small a p.1,p.2⟩) h)
  apply Rank.smaller _ (ok _ _ good (mono _ _ inc path) sep)
  rintro a h ⟨z,m,e⟩
  exact h (closed z a (test z m) e)

/-- A partition of the edges of one tree into pieces duplicates at
most one unit of terminal-merge budget per additional piece. -/
theorem pieces (k edges terminals blocks localMerges long : Nat)
    (pay : k * (blocks-1) ≤ edges)
    (account : terminals ≤ localMerges + blocks)
    (miss : long + localMerges + 1 ≤ terminals) :
    k * long ≤ edges := by
  exact Nat.le_trans (Nat.mul_le_mul_left k (by omega : long ≤ blocks-1)) pay

end LinearMatroid.PathWitness
