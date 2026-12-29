import LinearMatroid.SpanForecast
import LinearMatroid.Nomination

/-! Forecasting irreversible skips and charging star filters. -/
namespace LinearMatroid.HeavyExtrema
variable {Key State : Type}

structure Scan (Key State : Type) where
  live : State → Key → Bool
  act : State → Key → State
  used : ∀ s x, live s x = true → live (act s x) x = false
  persist : ∀ s x y, live s x = true → live s y = false → live (act s x) y = false

namespace Scan
variable (a : Scan Key State)

def step (s : State) (x : Key) := if a.live s x then a.act s x else s

def out (s : State) : List Key → List Key
  | [] => []
  | x :: xs => if a.live s x then x :: out (a.act s x) xs else out s xs

theorem replay (s : State) (xs : List Key) :
    (a.out s xs).foldl a.act s = xs.foldl a.step s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases e : a.live s x <;> simp [out,step,e,ih]

theorem stays (s : State) (xs : List Key) (y : Key) (off : a.live s y = false) :
    a.live (xs.foldl a.step s) y = false := by
  induction xs generalizing s with
  | nil => exact off
  | cons x xs ih =>
    apply ih
    unfold step
    split
    · exact a.persist _ _ _ ‹_› off
    · exact off

theorem byArrival (s : State) (pre : List Key) (x : Key) :
    a.live ((pre ++ [x]).foldl a.step s) x = false := by
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,step]
  split
  · exact a.used _ _ ‹_›
  · simp_all

/-- Replay a completed prefix on just its settled keys. Every omitted
key was ineligible at its actual arrival. -/
theorem erase (s : State) (xs : List Key) (keep : Key → Bool)
    (skip : ∀ l x r, xs = l ++ x::r → keep x = false →
      a.live (l.foldl a.step s) x = false) :
    a.out s (xs.filter keep) = a.out s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have rest := ih (a.step s x) (by
      intro l y r e h
      exact skip (x::l) y r (by simp [e]) h)
    cases h : keep x with
    | false =>
      have no := skip [] x xs rfl h
      simp only [List.foldl_nil] at no
      simpa [step,h,no,out] using rest
    | true =>
      cases e : a.live s x <;> simp [h,out,e] <;> simpa [step,e] using rest

/-- At the minimum lower endpoint no pending key is in pre. The
actual arrival may still be later, with an arbitrary intervening list. -/
theorem drop (s : State) (pre middle : List Key) (x : Key) (keep : Key → Bool)
    (skip : ∀ l y r, pre = l ++ y::r → keep y = false →
      a.live (l.foldl a.step s) y = false)
    (no : a.live ((pre.filter keep).foldl a.step s) x = false) :
    a.live ((pre ++ middle).foldl a.step s) x = false := by
  rw [← a.replay, a.erase s pre keep skip, a.replay] at no
  rw [List.foldl_append]
  exact a.stays _ _ _ no
end Scan

theorem low (n k r a z : Nat) (pos : 1 ≤ k) (rank : 65536*k*r ≤ n)
    (sample : 8*a ≤ n + 8*r) (miss : 32*z ≤ 5*n + 32*(k*r)) :
    3*(a+r+z) ≤ n := by
  have := Nat.le_mul_of_pos_left r pos
  rw [Nat.mul_assoc] at rank
  omega

theorem rounds (D z : Nat) (h w : Nat → Nat)
    (grow : ∀ i, h (i+1) ≤ h i + w i)
    (score : ∀ i, w i ≤ D*h i + z) (i : Nat) :
    w i ≤ (D+1)^i * (D*h 0 + z) := by
  apply Nat.le_trans (score i)
  induction i with
  | zero => simp
  | succ i ih =>
    have up := Nat.mul_le_mul_left D (grow i)
    have step := Nat.mul_le_mul_left D (score i)
    rw [Nat.mul_add] at up step
    rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_succ]
    have m := Nat.mul_le_mul_left D ih
    rw [Nat.mul_add, Nat.mul_comm D ((D+1)^i * _)] at m
    omega

theorem shrink (n D h w : Nat) (enough : 2 ≤ D)
    (small : D*h ≤ w) (sub : w ≤ n) :
    D*h ≤ w+h ∧ 2*(w+h) + 4*(n-w) + w ≤ 4*n := by
  have := Nat.mul_le_mul_right h enough
  omega

end LinearMatroid.HeavyExtrema
