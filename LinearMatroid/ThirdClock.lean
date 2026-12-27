import Std

/-! Finite-grid third largest bids. Charge a row the second highest
other bid when it reaches that threshold. -/
namespace LinearMatroid.ThirdClock
variable {α β : Type}

def total (xs : List α) (f : α → Nat) := (xs.map f).sum

theorem mono (xs : List α) (f g : α → Nat) (h : ∀ i ∈ xs, f i ≤ g i) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun i => total ys (f i)) = total ys (fun j => total xs (fun i => f i j)) := by
  have add (a b : β → Nat) :
      total ys (fun i => a i + b i) = total ys a + total ys b := by
    induction ys <;> simp [total] at * <;> omega
  induction xs with
  | nil => clear add; induction ys <;> simp [total] at * <;> assumption
  | cons x xs ih =>
    have e := add (f x) (fun j => total xs (fun i => f i j))
    simp [total] at *
    omega

theorem scale (xs : List α) (f : α → Nat) (c : Nat) :
    total xs (fun i => c * f i) = c * total xs f := by
  induction xs <;> simp [total, Nat.mul_add] at * <;> omega

def cnt (xs : List α) (b : α → Nat) (t : Nat) :=
  total xs fun i => if t ≤ b i then 1 else 0

theorem lower (xs : List α) (b pay : α → Nat) (t c : Nat)
    (good : ∀ i ∈ xs, t ≤ b i → c ≤ pay i) :
    c * cnt xs b t ≤ total xs pay := by
  unfold cnt
  rw [← scale]
  apply mono
  intro i hi
  split <;> simp_all

variable [DecidableEq α]
def others (xs : List α) (i : α) := xs.filter (· != i)

theorem erase (xs : List α) (nd : xs.Nodup) (i : α) (hi : i ∈ xs)
    (b : α → Nat) (t : Nat) :
    cnt (others xs i) b t + (if t ≤ b i then 1 else 0) = cnt xs b t := by
  induction xs with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨hn, hu⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hi with e | h
    · subst x
      have eq : others xs i = xs := by
        apply List.filter_eq_self.mpr
        intro y hy
        simp; grind
      unfold others at eq
      simp [others, eq, cnt, total, Nat.add_comm]
    · have ne : x ≠ i := by grind
      specialize ih hu h
      simp [cnt, total, others, ne] at *
      omega

theorem pointwise (xs : List α) (nd : xs.Nodup) (b second : α → Nat) (t : Nat)
    (hit : t = 0 ∨ 3 ≤ cnt xs b t) (next : cnt xs b (t+1) ≤ 2)
    (char2 : ∀ i ∈ xs, ∀ v, v ≤ second i ↔ v = 0 ∨ 2 ≤ cnt (others xs i) b v) :
    2*t ≤ total xs (fun i => if second i ≤ b i then second i else 0) := by
  rcases hit with h|h
  · simp [h]
  have aux (i : α) (hi : i ∈ xs) : t ≤ second i := by
    apply (char2 i hi t).mpr
    have := erase xs nd i hi b t
    grind
  by_cases two : cnt xs b (t+1) = 2
  · rw [Nat.mul_comm, ← two]
    apply lower
    intro i hi hb
    have := erase xs nd i hi b (t+1)
    have := char2 i hi (t+1)
    have := aux i hi
    grind
  · have f : 2*t ≤ t * cnt xs b t := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    apply Nat.le_trans f
    apply lower
    intro i hi hb
    have := erase xs nd i hi b (t+1)
    have := char2 i hi (t+1)
    have := aux i hi
    grind

/-- Sum over a finite sample space. For independent bids the last
hypothesis follows by freezing all bids except i's and using its tail. -/
theorem column (xs : List α) (nd : xs.Nodup) (samples : List β)
    (bid second : β → α → Nat) (third : β → Nat) (budget : α → Nat)
    (hit : ∀ s ∈ samples, third s = 0 ∨ 3 ≤ cnt xs (bid s) (third s))
    (next : ∀ s ∈ samples, cnt xs (bid s) (third s+1) ≤ 2)
    (char2 : ∀ s ∈ samples, ∀ i ∈ xs, ∀ v,
      v ≤ second s i ↔ v = 0 ∨ 2 ≤ cnt (others xs i) (bid s) v)
    (tail : ∀ i ∈ xs, total samples (fun s =>
      if second s i ≤ bid s i then second s i else 0) ≤ budget i) :
    2 * total samples third ≤ total xs budget := by
  rw [← scale]
  refine Nat.le_trans (mono samples _ (fun s => total xs (fun i =>
    if second s i ≤ bid s i then second s i else 0)) ?_) ?_
  · intro s hs
    exact pointwise xs nd _ _ _ (hit s hs) (next s hs) (char2 s hs)
  · rw [swap]
    exact mono xs _ _ tail

/-- For a fixed threshold v on a fiber of other bids, the tail bound
v times the number of bids at least v controls the whole charge. -/
theorem fiber (coins : List β) (bid : β → Nat) (v w : Nat)
    (bound : v * cnt coins bid v ≤ w) :
    total coins (fun s => if v ≤ bid s then v else 0) ≤ w := by
  unfold cnt at bound
  rw [← scale] at bound
  exact Nat.le_trans (mono coins _ _ (by intro i _; split <;> simp)) bound

/-- At an internal binary node two copies of the support of the
whole subtree reduce its best score to two. -/
theorem tree (x y a b : Nat) (left : x ≤ a+2) (right : y ≤ b+2) :
    x+y ≤ a+b+(if 3 ≤ x+y then 2 else 0)+2 := by split <;> omega

/-- Weighted margin pays directly for both children, using coefficient D
on smaller rank and surcharge 1/D on the heavy columns. -/
theorem saving (n r w h D z : Nat) (fits : w ≤ r) (size : w ≤ n)
    (profit : (D+1)*h + z ≤ D*w) :
    (w+h + D*h) + (n-w + D*(r-w)) + z ≤ n+D*r := by
  have := Nat.mul_le_mul_left D fits
  rw [Nat.mul_sub]
  rw [Nat.add_mul, Nat.one_mul] at profit
  omega

/-- An omitted root leaves at most two units of profit per half,
including after arbitrary additional incidences. -/
theorem halves (x y a b c D : Nat) (left : x ≤ a+2) (right : y ≤ b+2)
    (more : a+b ≤ c) (price : 1 ≤ D) : x+y ≤ D*c+4 := by
  have := Nat.mul_le_mul_right c price
  omega

end LinearMatroid.ThirdClock
