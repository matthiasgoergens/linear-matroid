import LinearMatroid.FaceWidth
import LinearMatroid.MutualRelease

/-! Undo pairs for count-valued projections, with arbitrary frozen counts. -/
namespace LinearMatroid.HalfRelease
open Classical MutualRelease
variable {α : Type}

def pair (F : Mask α → α → Nat) (S : Mask α) (x y : α) :=
  S x ∧ S y ∧ F (dropOne x S) = F (dropOne y S) ∧ F (dropOne x S) ≠ F S

theorem square (F : Mask α → α → Nat) (b : α → Nat) (S : Mask α) (x y : α)
    (ne : x ≠ y) (hx : ¬ S x) (hy : ¬ S y)
    (fixed : ∀ T i, ¬ T i → F T i = b i)
    (persist : ∀ T i, F (add i T) i = b i → F (add i T) = F T) :
    pair F (add x (add y S)) x y ↔
      F (add x S) = F S ∧ F (add y S) = F S ∧ F (add x (add y S)) ≠ F S := by
  have dx : dropOne x (add x (add y S)) = add y S := by
    funext z; simp [dropOne,add]; grind
  have dy : dropOne y (add x (add y S)) = add x S := by
    funext z; simp [dropOne,add]; grind
  unfold pair
  rw [dx,dy]
  constructor
  · rintro ⟨_,_,eq,diff⟩
    have h := persist S x (by rw [← eq]; exact fixed _ _ (by simp [add,ne,hx]))
    exact ⟨h,eq.trans h,fun e => diff ((eq.trans h).trans e.symm)⟩
  · rintro ⟨a,b',c⟩
    exact ⟨Or.inl rfl,Or.inr (Or.inl rfl),b'.trans a.symm,fun h => c (h.symm.trans b')⟩

/-- Freezing one label can change multiple units, all other changes
going in the opposite direction. -/
def opposite (f g : α → Nat) (x : α) :=
  (f x < g x ∧ ∀ i, i ≠ x → g i ≤ f i) ∨
  (g x < f x ∧ ∀ i, i ≠ x → f i ≤ g i)

theorem support (f g : α → Nat) (x y z : α) (ne : x ≠ y)
    (a : opposite f g x) (b : opposite f g y) (zx : z ≠ x) (zy : z ≠ y) :
    f z = g z := by
  rcases a with ⟨l,h⟩|⟨l,h⟩ <;> rcases b with ⟨r,k⟩|⟨r,k⟩ <;>
    have := h y (Ne.symm ne) <;> have := h z zx <;> have := k z zy <;> omega

theorem matching (F : Mask α → α → Nat) (S : Mask α) (x y z : α)
    (undo : ∀ i, F (dropOne i S) ≠ F S → opposite (F S) (F (dropOne i S)) i)
    (xy : x ≠ y) (xz : x ≠ z) (a : pair F S x y) (b : pair F S x z) : y = z := by
  have h := undo x a.2.2.2
  have k : opposite (F S) (F (dropOne x S)) y := by
    rw [a.2.2.1]; apply undo; rw [← a.2.2.1]; exact a.2.2.2
  apply Classical.byContradiction
  intro ne
  have eq := support _ _ x y z xy h k (Ne.symm xz) (Ne.symm ne)
  have u : opposite (F S) (F (dropOne x S)) z := by
    rw [b.2.2.1]; apply undo; rw [← b.2.2.1]; exact b.2.2.2
  rcases u with ⟨l,_⟩|⟨l,_⟩ <;> omega

/-- A chain of length j uses at least 2j-3 edges. -/
theorem chain (j : Nat) : 4*j ≤ 6+j*(j-1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    cases j with
    | zero => decide
    | succ j =>
      simp only [Nat.succ_sub_one,Nat.succ_mul,Nat.mul_succ] at *
      omega

/-- Mass-scaled expected errors. The odds of exclusion are c to one. -/
theorem excess (c k d m h e splits left errors : Nat)
    (vertices : d ≤ 2*k) (pairs : m ≤ k)
    (single : h = c*d) (double : e = c*c*m)
    (loss : splits ≤ left+2*k) (bound : 2*errors+left ≤ 2*(h+e)) :
    2*errors+splits ≤ 2*((c+1)*(c+1)*k) := by
  have := Nat.mul_le_mul_left c vertices
  have := Nat.mul_le_mul_left (c*c) pairs
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc,
    Nat.mul_left_comm c 2] at *
  omega

/-- Stronger bound when all counts start at one. -/
theorem balanced (n s k h e t u errors : Nat)
    (partition : s+h+u = n) (width : 2*u ≤ 3*t+e)
    (charge : 2*errors+2*(s+t) ≤ n+2*k) :
    6*errors+n+2*s ≤ 6*k+4*h+2*e := by omega

/-- Deleting one uniformly chosen sample member loses at most
two shares of the movement. Use j = t+2. -/
theorem thinning (t k remaining : Nat) (loss : (t+2)*k ≤ remaining+2*k) :
    t*k ≤ remaining := by rw [Nat.add_mul] at loss; omega

/-- Fixed-size interpolation. Here s = a+1 and d is the
number outside the sample. -/
theorem layers (a d : Nat) :
    let s := a+1
    let n := s+d
    s*a+2*s*d+d*(d-1) = n*(a+d) ∧
    3*s*a+4*s*d+d*(d-1) = (n+2*s)*(a+d) := by
  cases d <;> simp only [Nat.zero_sub,Nat.succ_sub_one] <;> constructor <;> grind

theorem budget (n sample repair errors : Nat)
    (pilot : 8*sample ≤ n) (prediction : 50*errors ≤ 3*n)
    (squareCost : 7*repair ≤ 4*n+35*errors) :
    280*(sample+repair) ≤ 279*n := by omega

end LinearMatroid.HalfRelease
