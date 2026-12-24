import LinearMatroid.ReciprocalWidth

/-! Coordinate algebra for repeated spacer elimination over GF(2). -/
namespace LinearMatroid.BinarySpacer

variable {S : Type}

abbrev Row (S : Type) := S → Bool

def plus (x y : Row S) : Row S := fun j => x j ^^ y j
def scale (a : Bool) (x : Row S) : Row S := fun j => a && x j

/-- Eliminating one spacer sends z to z + L(z). Here L(z) is the
row of corrections after solving through the selected path. -/
def pass (L : Row S → Row S) (z : Row S) := plus z (L z)

theorem twice (L : Row S → Row S)
    (lin : ∀ x y, L (plus x y) = plus (L x) (L y))
    (z : Row S) : pass L (pass L z) = plus z (L (L z)) := by
  unfold pass
  rw [lin]
  funext j
  simp only [plus]
  cases z j <;> cases L z j <;> cases L (L z) j <;> rfl

/-- The square correction is rank one when the selected rows on the
path have just one nonzero on its columns. -/
theorem square (L : Row S → Row S) (p : Row S → Bool) (e : Row S)
    (J : S → Prop)
    (onlyJ : ∀ x y, (∀ j, J j → x j = y j) → L x = L y)
    (single : ∀ x j, J j → L x j = (p x && e j))
    (zero : L (fun _ => false) = fun _ => false)
    (z : Row S) : L (L z) = scale (p z) (L e) := by
  cases h : p z with
  | false =>
    have a : L (L z) = L (fun _ => false) :=
      onlyJ _ _ (by intro j hj; simp [single z j hj, h])
    rw [a,zero]
    funext j; simp [scale]
  | true =>
    have a : L (L z) = L e :=
      onlyJ _ _ (by intro j hj; simp [single z j hj, h])
    rw [a]
    funext j; simp [scale]

def project (p : Row S → Bool) (v z : Row S) := plus z (scale (p z) v)

theorem killed (p : Row S → Bool) (v : Row S)
    (lin : ∀ x y, p (plus x y) = (p x ^^ p y))
    (one : p v = true) (z : Row S) : p (project p v z) = false := by
  unfold project
  rw [lin]
  cases h : p z with
  | false =>
    have a : scale false v = plus v v := by funext j; simp [scale, plus]
    rw [a,lin]; simp
  | true =>
    have a : scale true v = v := by funext j; simp [scale]
    rw [a,one]; rfl

theorem repeatPair (p : Row S → Bool) (v : Row S)
    (lin : ∀ x y, p (plus x y) = (p x ^^ p y))
    (one : p v = true) (z : Row S) :
    project p v (project p v z) = project p v z := by
  have h := killed p v lin one z
  unfold project at *
  rw [h]
  funext j; simp [plus, scale]

/-- Strict row-space inclusion, given a member with nonzero parity.
The image description uses linearity of the projection. -/
theorem proper (p : Row S → Bool) (v : Row S)
    (lin : ∀ x y, p (plus x y) = (p x ^^ p y)) (one : p v = true)
    (W : Row S → Prop) (inside : W v) (closed : ∀ x y, W x → W y → W (plus x y)) :
    (∀ z, W z → W (project p v z)) ∧
    ¬ ∃ z, W z ∧ project p v z = v := by
  constructor
  · intro z hz
    unfold project
    apply closed _ _ hz
    cases p z with
    | false =>
      have a : scale false v = plus v v := by funext j; simp [scale, plus]
      rw [a]; exact closed _ _ inside inside
    | true =>
      have a : scale true v = v := by funext j; simp [scale]
      rw [a]; exact inside
  · rintro ⟨z,_,h⟩
    have a := killed p v lin one z
    rw [h,one] at a
    contradiction

/-- Solve the bidiagonal path system by forward substitution.
Only the first incoming coordinate and last outgoing coordinate
contribute in the loop elimination. -/
def solvePath (b : Nat → Bool) : Nat → Bool
  | 0 => b 0
  | i+1 => b (i+1) ^^ solvePath b i

theorem pathEq (b : Nat → Bool) (i : Nat) :
    solvePath b (i+1) ^^ solvePath b i = b (i+1) := by
  rw [solvePath]
  cases b (i+1) <;> cases solvePath b i <;> rfl

theorem pathEntry (b : Nat → Bool) (n : Nat) (sparse : ∀ i, i < n → b (i+1) = false) :
    solvePath b n = b 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [solvePath, sparse n (by omega), ih (by intros; apply sparse; omega)]
    simp

/-- At most k bad slices per depth and balanced median splits.
Use actual sizes (with the median removed). -/
theorem tail (n k b : Nat) (levels : List Nat) (big : k ≤ 2^b)
    (cap : ∀ i, 2^(b+i) * levels.getD i 0 ≤ k*n) : levels.sum ≤ 2*n := by
  have h := LinearMatroid.ReciprocalWidth.tail n k b levels cap
  have z := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right n big)
  rw [Nat.mul_left_comm 2 (2^b) n] at z
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h z) (by exact Nat.two_pow_pos b)

end LinearMatroid.BinarySpacer
