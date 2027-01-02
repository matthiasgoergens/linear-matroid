import LinearMatroid.PoolRelease

/-! Charge shared labels once across siblings and charge only
the exceptional labels individually. -/
namespace LinearMatroid.SiblingPool
open Classical Freeze
noncomputable section
variable {α β : Type}

def localKeys (F : Mask α → Mask β) (A T : Mask α) : Mask β :=
  fun x => ∃ i, T i ∧ F (add i A) x

def gaps (F : Mask α → Mask β) (A T : Mask α) (P : Mask β) : Mask β :=
  fun x => F (join A T) x ∧ ¬ P x ∧ ¬ localKeys F A T x

/-- C is the parent's pool. T is a colour and D is the common
padding. S and U are the two training masks of the next level,
or either can be empty. Contracting the colour removes its own
nominees from the next pool. -/
theorem cover (F : Mask α → Mask β)
    (up : ∀ {X Y}, Sub X Y → Sub (F X) (F Y))
    (A T D S U : Mask α) (C : Mask β) (ud : Sub U D) :
    Sub (fun x => F (join (join A T) U) x ∧ ¬ F (join (join A T) S) x)
        (join (join C (localKeys F A D)) (gaps F A (join T D) C)) := by
  rintro x ⟨w,lost⟩
  by_cases c : C x
  · exact .inl (.inl c)
  by_cases d : localKeys F A D x
  · exact .inl (.inr d)
  refine .inr ⟨up ?_ x w,c,?_⟩
  · intro y h
    rcases h with (a|t)|u
    · exact .inl a
    · exact .inr (.inl t)
    · exact .inr (.inr (ud _ u))
  · rintro ⟨i,t|e,h⟩
    · apply lost
      refine up ?_ x h
      rintro y (rfl|a)
      · exact .inl (.inr t)
      · exact .inl (.inl a)
    · exact d ⟨i,e,h⟩

theorem shared (P D : Mask β) (E : α → Mask β) (cs : List α) (xs : List β) :
    sizeOfMask (fun x => ∃ i ∈ cs, join (join P D) (E i) x) xs ≤
      sizeOfMask P xs + sizeOfMask D xs + (cs.map fun i => sizeOfMask (E i) xs).sum := by
  have count (x : β) (h : ∃ i ∈ cs, E i x) :
      1 ≤ (cs.map fun i => if E i x then 1 else 0).sum := by
    induction cs with
    | nil => simp at h
    | cons i t ih =>
      simp only [List.map_cons,List.sum_cons]
      by_cases e : E i x
      · simp [e]
      · have := ih (by simp at h; grind)
        omega
  unfold sizeOfMask
  induction xs with
  | nil => simp [tally]
  | cons x t ih =>
    have e : (cs.map fun i => tally (fun y _ => E i y) (x::t)).sum =
        (cs.map fun i => if E i x then 1 else 0).sum +
        (cs.map fun i => tally (fun y _ => E i y) t).sum := by
      clear ih count
      simp only [tally]
      induction cs <;> simp only [List.map_nil,List.map_cons,List.sum_nil,List.sum_cons] <;> omega
    rw [e,tally,tally,tally]
    have c := count x
    unfold join
    unfold join at ih
    split
    · next h =>
        obtain ⟨i,m,g⟩ := h
        rcases g with (p|d)|u
        · rw [ite_eq_left p]; omega
        · rw [ite_eq_left d]; omega
        · have := c ⟨i,m,u⟩
          omega
    · omega
end

/-- The normalised population exponent plus one and the previous
colour exponent. -/
def schedule : Nat → Nat × Nat
  | 0 => (1,0)
  | j+1 => let (u,v) := schedule j; (2*u+v,u+v)

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k+2 => fib (k+1) + fib k

theorem fibonacci (j : Nat) :
    schedule j = (fib (2*j+1),fib (2*j)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [schedule,ih,Nat.mul_succ]
    simp only [fib]
    congr 1 <;> omega

theorem budgets (n z N m t v : Nat) (hv : 1 ≤ v) (a : t = z*N) (b : m = 16*t*v) :
    z*(N*n) = t*n ∧ 2*t*8*v = m ∧ 2*z*N*n ≤ m*n := by
  subst t m
  constructor
  · grind
  constructor
  · grind
  · have h := Nat.mul_le_mul_left (2*z*N*n) (show 1 ≤ v by omega)
    grind

/-- d is the common padding rate, s the child's training rate,
e the top-up probability for absent rows, and q the colour rate. -/
theorem padRate (m d s e q : Rat) (hm : 2 ≤ m) (hd : (m-1)*d = 1)
    (hs : 0 ≤ s) (small : 4*m*s ≤ 3) (fill : (1-s)*e = d-s)
    (colour : m*q = 1) :
    0 ≤ e ∧ e ≤ 1 ∧ s+(1-s)*e = d ∧ q+(1-q)*d = 2*q := by
  have dn : 0 ≤ d := by
    apply Classical.byContradiction; intro bad
    have := Rat.mul_nonneg (show 0 ≤ m-1 by grind) (show 0 ≤ -d by grind)
    grind
  have := Rat.mul_nonneg (show 0 ≤ m-2 by grind) dn
  have := Rat.mul_nonneg (show 0 ≤ m-2 by grind) hs
  have le : s ≤ d := by
    apply Classical.byContradiction; intro bad
    have := Rat.mul_nonneg (show 0 ≤ m by grind) (show 0 ≤ s-d by grind)
    grind
  have := congrArg (fun a => a*q) hd
  have := congrArg (fun a => a*d) colour
  have low : 0 ≤ e := by
    apply Classical.byContradiction; intro bad
    have := Rat.mul_pos (show 0 < 1-s by grind) (show 0 < -e by grind)
    grind
  have high : e ≤ 1 := by
    apply Classical.byContradiction; intro bad
    have := Rat.mul_pos (show 0 < 1-s by grind) (show 0 < e-1 by grind)
    grind
  grind

theorem poolSize (r : Nat → Nat) (n z : Nat) (base : z*r 0 ≤ n)
    (step : ∀ j, z*r (j+1) ≤ z*r j + 21*n) (j : Nat) :
    z*r j ≤ (1+21*j)*n := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    have := step j
    grind

end LinearMatroid.SiblingPool
