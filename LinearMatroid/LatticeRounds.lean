import Std

/-! Supporting scores isolate a translated child matrix in the lattice lift. -/
namespace LinearMatroid.LatticeRounds

def dx (b t d : Int) := 4*b*t+d
def dz (b c t d : Int) := 4*b*(c-t*t)-2*t*d
def score (t x z : Int) := 2*t*x+z

theorem gap (b c t u d : Int) :
    4*b*(c+t*t) - score t (dx b u d) (dz b c u d) =
      (t-u)*(4*b*(t-u)-2*d) := by
  unfold score dx dz
  grind

theorem strict (b c t u d : Int) (lo : -b < d) (hi : d < b) (ne : t ≠ u) :
    score t (dx b u d) (dz b c u d) < 4*b*(c+t*t) := by
  have h : 0 < (t-u)*(4*b*(t-u)-2*d) := by
    by_cases lt : u < t
    · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ t-u by omega)
        (show 0 ≤ 4*b by omega)
      exact Int.mul_pos (by omega) (by omega)
    · have := Int.mul_le_mul_of_nonneg_left (show t-u ≤ -1 by omega)
        (show 0 ≤ 4*b by omega)
      rw [← Int.neg_mul_neg (t-u) (4*b*(t-u)-2*d)]
      exact Int.mul_pos (by omega) (by omega)
  have := gap b c t u d
  omega

theorem same (b c t d : Int) :
    score t (dx b t d) (dz b c t d) = 4*b*(c+t*t) := by
  have h := gap b c t t d
  simp at h
  omega

/-- A cross-side comparison internal to a child determines the slope. -/
theorem cross (b t u d e : Int) (lo : -b < d) (hi : d < b)
    (lo' : -b < e) (hi' : e < b) (h : dx b t d = dx b u e) : t = u := by
  unfold dx at h
  by_cases lt : t < u
  · have h2 := Int.mul_le_mul_of_nonneg_left (show t+1 ≤ u by omega) (show 0 ≤ 4*b by omega)
    rw [Int.mul_add] at h2
    omega
  by_cases gt : u < t
  · have h1 := Int.mul_le_mul_of_nonneg_left (show u+1 ≤ t by omega) (show 0 ≤ 4*b by omega)
    rw [Int.mul_add] at h1
    omega
  omega

/-- Distinct points on the same side determine the slope too. -/
theorem within (t u d : Int) (ne : d ≠ 0) (h : -2*t*d = -2*u*d) : t = u := by
  have e : (-2*t - -2*u)*d = 0 := by rw [Int.sub_mul,h]; omega
  have := (Int.mul_eq_zero.mp e).resolve_right ne
  omega

theorem exposure (n L clean boundary damaged queries errors : Nat)
    (partition : n ≤ clean + boundary + damaged)
    (hits : L * damaged ≤ 2 * queries)
    (bits : clean ≤ 2 * errors) :
    L * n ≤ L * (2 * errors + boundary) + 2 * queries := by
  have := Nat.mul_le_mul_left L (show n ≤ 2 * errors + boundary + damaged by omega)
  rw [Nat.mul_add] at this
  omega


/-- The support loss in the higher-dimensional construction. -/
def dot : List (Int × Int) → Int
  | [] => 0
  | (x,y) :: xs => 2*x*y - y*y + dot xs

def norm : List (Int × Int) → Int
  | [] => 0
  | (x,_) :: xs => x*x + norm xs

theorem supporting (xs : List (Int × Int)) :
    dot xs ≤ norm xs ∧ (dot xs = norm xs ↔ ∀ z ∈ xs, z.1 = z.2) := by
  induction xs with
  | nil => simp [dot,norm]
  | cons z xs ih =>
    obtain ⟨x,y⟩ := z
    have sq : x*x - (2*x*y-y*y) = (x-y)*(x-y) := by grind
    simp only [dot,norm,List.forall_mem_cons]
    by_cases h : x = y
    · subst x
      rw [show 2*y*y-y*y = y*y by grind]
      simpa using ih
    · have pos : 0 < (x-y)*(x-y) := by
        by_cases u : y < x
        · exact Int.mul_pos (by omega) (by omega)
        rw [← Int.neg_mul_neg (x-y) (x-y)]
        exact Int.mul_pos (by omega) (by omega)
      omega

/-- Number of labels exposed by disjoint internal comparisons,
summed over all choices of hidden direction. -/
theorem collision {α β : Type} (hit : α → β → Bool)
    (unique : ∀ x t u, hit x t = true → hit x u = true → t = u)
    (dirs : List β) (nd : dirs.Nodup) (batch : List α) :
    (dirs.map (fun t => (batch.filter (fun x => hit x t)).length)).sum ≤ batch.length := by
  induction batch with
  | nil => simp; clear nd; induction dirs <;> simp_all
  | cons x xs ih =>
    have one : (dirs.filter (hit x)).length ≤ 1 := by
      generalize eq : dirs.filter (hit x) = ys
      have nodup := nd.filter (hit x)
      rw [eq] at nodup
      match ys with
      | [] => simp
      | [_] => simp
      | t::u::tail =>
        have ht : t ∈ dirs.filter (hit x) := by rw [eq]; simp
        have hu : u ∈ dirs.filter (hit x) := by rw [eq]; simp
        have := unique x t u (List.mem_filter.mp ht).2 (List.mem_filter.mp hu).2
        simp [this] at nodup
    have step (ts : List β) :
        (ts.map (fun t => ((x::xs).filter (fun y => hit y t)).length)).sum =
        (ts.map (fun t => (xs.filter (fun y => hit y t)).length)).sum +
        (ts.filter (hit x)).length := by
      induction ts with
      | nil => rfl
      | cons t ts ht =>
        rw [List.map_cons,List.sum_cons,ht,List.map_cons,List.sum_cons]
        cases hx : hit x t <;> simp only [List.filter_cons,
          hx,Bool.false_eq_true,ite_false,ite_true,List.length_cons] <;> omega
    rw [step,List.length_cons]
    omega

end LinearMatroid.LatticeRounds
