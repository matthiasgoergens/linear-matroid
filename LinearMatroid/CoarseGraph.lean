import Std

/-! Block-end tests and the amount of slack on the nonhit side. -/
namespace LinearMatroid.CoarseGraph

/-- Total visits before and including the q-th success, truncated
at n trials, summed over all tapes with c tails per head. -/
def visits (c : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => 0
  | n+1, q+1 => (c+1)^(n+1) + visits c n q + c*visits c n (q+1)

theorem overshoot (c n q : Nat) :
    visits c n q ≤ (c+1)^n*((c+1)*q) := by
  induction n generalizing q with
  | zero => simp [visits]
  | succ n ih =>
    cases q with
    | zero => simp [visits]
    | succ q =>
      have := ih q
      have := Nat.mul_le_mul_left c (ih (q+1))
      rw [visits,Nat.pow_succ]
      grind

/-- Scan complete chunks by their last bit. The result counts
successful probes and indicates whether all probes succeeded. -/
def scan (q : Nat) : Nat → Nat → Nat × Bool
  | 0, _ => (0,true)
  | t+1, hits =>
    if q ≤ hits then
      let (j,b) := scan q t (hits-q)
      (j+1,b)
    else (0,false)

theorem chunks (q t hits : Nat) :
    let (j,b) := scan q t hits
    q*j ≤ hits ∧ (b = true → q*t ≤ hits) ∧ (b = false → hits < q*(j+1)) := by
  induction t generalizing hits with
  | zero => simp [scan]
  | succ t ih =>
    by_cases h : q ≤ hits
    · have aux := ih (hits-q)
      simp only [scan,h,ite_true,Nat.mul_succ]
      simp only [Nat.mul_succ] at aux
      rcases aux with ⟨a,b,c⟩; refine ⟨by omega,fun e => ?_,fun e => ?_⟩
      · have := b e; omega
      · have := c e; omega
    · simp [scan,h]; omega

end LinearMatroid.CoarseGraph
