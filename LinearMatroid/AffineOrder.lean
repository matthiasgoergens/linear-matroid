import Std

/-! Binary evaluation greediness via degree in the coordinates of the order.
The head coefficient of f is f(0,x) xor f(1,x). -/
namespace LinearMatroid.AffineOrder

def wt : List Bool → Nat
  | [] => 0
  | b::xs => b.toNat + wt xs

def before : List Bool → List Bool → Prop
  | a::xs, b::ys => (a = false ∧ b = true) ∨ (a = b ∧ before xs ys)
  | _, _ => False

def low : Nat → Nat → (List Bool → Bool) → Prop
  | 0, _, _ => True
  | m+1, d, f =>
    low m d (fun x => f (false::x)) ∧
      match d with
      | 0 => ∀ x, x.length = m → f (false::x) = f (true::x)
      | k+1 => low m k (fun x => f (false::x) ^^ f (true::x))

theorem zero (m d : Nat) : low m d (fun _ => false) := by
  induction m generalizing d with
  | zero => trivial
  | succ m ih =>
    refine ⟨ih d,?_⟩
    cases d with
    | zero => exact fun _ _ => rfl
    | succ k => exact ih k

def chosen (d : Nat) (x : List Bool) :=
  ∃ f, low x.length d f ∧ f x = true ∧
    ∀ y, y.length = x.length → before y x → f y = false

theorem greedy (d : Nat) (x : List Bool) : chosen d x ↔ wt x ≤ d := by
  induction x generalizing d with
  | nil =>
    exact ⟨fun _ => Nat.zero_le _, fun _ =>
      ⟨fun _ => true, trivial,rfl,by intro y _ h; cases y <;> contradiction⟩⟩
  | cons b x ih =>
    cases b with
    | false =>
      simp only [wt,Bool.toNat_false,Nat.zero_add,←ih d]
      constructor
      · rintro ⟨f,h,a,z⟩
        exact ⟨fun t => f (false::t),h.1,a,
          fun y l p => z (false::y) (by simp [l]) (.inr ⟨rfl,p⟩)⟩
      · rintro ⟨f,h,a,z⟩
        let g := fun t : List Bool => f t.tail
        have w : low (false::x).length d g := by
          refine ⟨h,?_⟩
          cases d with
          | zero => exact fun _ _ => rfl
          | succ k => simpa [g] using (show low x.length k
              (fun t => f t ^^ f t) by simpa using zero x.length k)
        refine ⟨g,w,a,?_⟩
        rintro (_|⟨b,y⟩) l p
        · contradiction
        exact z y (by simpa using l) (by simp [before] at p; exact p.2)
    | true =>
      constructor
      · rintro ⟨f,h,a,z⟩
        have e (t : List Bool) (l : t.length = x.length) : f (false::t) = false :=
          z (false::t) (by simp [l]) (.inl ⟨rfl,rfl⟩)
        cases d with
        | zero =>
          have v := h.2 x rfl
          rw [e x rfl,a] at v
          contradiction
        | succ k =>
          have u : chosen k x := by
            refine ⟨fun t => f (false::t) ^^ f (true::t),h.2,by simp [e x rfl,a],?_⟩
            intro y l p
            have := z (true::y) (by simp [l]) (.inr ⟨rfl,p⟩)
            simp [e y l,this]
          have := (ih k).mp u
          simp only [wt,Bool.toNat_true]
          omega
      · intro h
        simp only [wt,Bool.toNat_true] at h
        cases d with
        | zero => omega
        | succ k =>
          obtain ⟨f,w,a,z⟩ := (ih k).mpr (by omega)
          let g : List Bool → Bool
            | true::t => f t
            | _ => false
          refine ⟨g,⟨zero x.length _,?_⟩,a,?_⟩
          · change low x.length k (fun t => false ^^ f t)
            simpa using w
          rintro (_|⟨b,y⟩) l p
          · contradiction
          cases b with
          | false => rfl
          | true => exact z y (by simpa using l) (by simpa [before] using p)

/-- Querying in a fixed direction reads a single coordinate. -/
theorem read (x v : List Bool) (same : x.length = v.length)
    (h : v.any id = true) :
    before x (List.zipWith (· ^^ ·) x v) ↔ x[v.idxOf true]? = some false := by
  induction x generalizing v with
  | nil => cases v <;> simp_all
  | cons b x ih =>
    cases v with
    | nil => contradiction
    | cons a v =>
      cases a with
      | true => cases b <;> simp [before]
      | false =>
        have r := ih v (by simpa using same) (by simpa using h)
        cases b <;> simp [before,List.idxOf_cons,r]

/-- Pairing a direction with one more flipped coordinate cannot
increase overlap of two down-sets. The entries are counts at bits
0,1 over two complementary settings of the other coordinates. -/
theorem overlap (a b c d : Nat) (h : b ≤ a) (k : d ≤ c) :
    a*d + b*c ≤ a*c + b*d := by
  have h₁ := Nat.mul_le_mul_left a k
  have h₂ := Nat.mul_le_mul_left b k
  have h₃ := Nat.mul_le_mul_right (c-d) h
  rw [Nat.mul_sub,Nat.mul_sub] at h₃
  omega

/-- For a zero-sum test vector a the common off-diagonal entry
of an exchangeable covariance matrix subtracts from the diagonal. -/
def sum (xs : List Rat) : Rat := xs.sum

theorem row (xs : List Rat) (h : sum xs = 0) (diag off a : Rat) :
    diag*a + off*(sum xs - a) = (diag-off)*a := by
  rw [h]; grind

/-- Use the vector of conditional shifts itself as the test.
After Cauchy-Schwarz, cancel its squared norm if positive. -/
theorem event (p v norm : Rat) (nn : 0 ≤ norm) (hv : 0 ≤ v)
    (cs : p * norm * norm ≤ v * norm) : p * norm ≤ v := by
  by_cases h : norm = 0
  · subst norm; grind
  apply Classical.byContradiction
  intro bad
  have := Rat.mul_pos (show 0 < p*norm-v by grind) (show 0 < norm by grind)
  grind

/-- Outside a small span the common shift is pinned by zero sum.
The hypotheses are the two resulting bounds on squared norm. -/
theorem outside (inside rest u b c cap : Rat)
    (a : inside ≤ cap) (bound : u*b*b ≤ cap) (h : rest*c = -u*b)
    (small : u ≤ rest) (nn : 0 ≤ u) :
    inside + rest*c*c ≤ 2*cap := by
  have eq : rest*c*c = -(u*b*c) := by rw [h]; grind
  have sq := Rat.mul_nonneg nn (show 0 ≤ (b+c)*(b+c) by
    rcases (show 0 ≤ b+c ∨ b+c ≤ 0 from Rat.le_total) with k|k
    · exact Rat.mul_nonneg k k
    · have := Rat.mul_nonneg (show 0 ≤ -(b+c) by grind) (show 0 ≤ -(b+c) by grind)
      grind)
  have more := Rat.mul_nonneg (show 0 ≤ rest-u by grind)
    (show 0 ≤ c*c by
      rcases (show 0 ≤ c ∨ c ≤ 0 from Rat.le_total) with k|k
      · exact Rat.mul_nonneg k k
      · have := Rat.mul_nonneg (show 0 ≤ -c by grind) (show 0 ≤ -c by grind)
        grind)
  grind

end LinearMatroid.AffineOrder
