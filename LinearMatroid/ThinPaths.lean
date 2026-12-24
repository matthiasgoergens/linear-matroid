import Std

/-! A fixed report gives a list of possible next labels at every prefix.
Count paths hitting these lists at least k times. States can include
arbitrary prefix history. -/
namespace LinearMatroid.ThinPaths
variable {α : Type}

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

def count (next : α → List α) (hit : α → α → Bool) : Nat → α → Nat → Nat
  | 0, _, k => if k = 0 then 1 else 0
  | n+1, s, k =>
    ((next s).map (fun t => count next hit n t (if hit s t then k-1 else k))).sum

inductive Thin (next : α → List α) (hit : α → α → Bool) (b : Nat) : Nat → α → Prop where
  | done (s) : Thin next hit b 0 s
  | step {n s} (arity : (next s).length = n+1)
      (few : b * (next s).countP (hit s) ≤ n+1)
      (tail : ∀ t ∈ next s, Thin next hit b n t) : Thin next hit b (n+1) s

theorem aggregate (xs : List α) (f : α → Nat) (p : α → Bool) (u b c : Nat)
    (each : ∀ x ∈ xs, u * f x ≤ if p x then b*c else c) :
    u * (xs.map f).sum ≤ (xs.length + b * xs.countP p) * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := each x (by simp)
    have z := ih (fun y m => each y (by simp [m]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,List.countP_cons,Nat.mul_add]
    split <;> simp_all only [Bool.false_eq_true,↓reduceIte,Nat.mul_one,Nat.mul_zero,Nat.add_mul,Nat.one_mul] <;> omega

theorem tailBound {next : α → List α} {hit : α → α → Bool} {b n : Nat} {s : α}
    (pos : 0 < b) (h : Thin next hit b n s) (k : Nat) :
    b^k * count next hit n s k ≤ 2^n * fac n := by
  induction h generalizing k with
  | done => by_cases a : k = 0 <;> simp [count,fac,a]
  | @step n s arity few _ ih =>
    rw [count]
    apply Nat.le_trans (aggregate _ _ (hit s) _ b (2^n * fac n) ?_)
    · have a := Nat.mul_le_mul_right (2^n * fac n)
        (show (next s).length + b * (next s).countP (hit s) ≤ 2*(n+1) by omega)
      rw [fac,Nat.pow_succ]
      exact Nat.le_trans a (Nat.le_of_eq (by ac_rfl))
    · intro t m
      by_cases e : hit s t = true
      · simp only [e,↓reduceIte]
        cases k with
        | zero =>
          exact Nat.le_trans (ih t m 0) (Nat.le_mul_of_pos_left _ pos)
        | succ k =>
          simp only [Nat.succ_sub_one,Nat.pow_succ]
          exact Nat.le_trans (Nat.le_of_eq (by rw [Nat.mul_comm (b^k),Nat.mul_assoc]))
            (Nat.mul_le_mul_left b (ih t m k))
      · simpa [e] using ih t m k

end LinearMatroid.ThinPaths

namespace LinearMatroid.ThinPaths
variable {α : Type}

/-- Union bound over at most 2^depth short comparison transcripts.
The next-label test can depend on the transcript. -/
theorem reports {next : α → List α} {b n depth : Nat} {s : α}
    (pos : 0 < b) (tests : List (α → α → Bool)) (short : tests.length ≤ 2^depth)
    (thin : ∀ hit ∈ tests, Thin next hit b n s) (k : Nat) :
    b^k * (tests.map (fun hit => count next hit n s k)).sum ≤ 2^(depth+n) * fac n := by
  have a : b^k * (tests.map (fun hit => count next hit n s k)).sum ≤
      tests.length * (2^n * fac n) := by
    apply Nat.le_trans (aggregate _ _ (fun _ => false) _ 0 (2^n * fac n) ?_)
    · simp
    · intro hit m
      simpa using tailBound pos (thin hit m) k
  rw [Nat.pow_add,Nat.mul_assoc]
  exact Nat.le_trans a (Nat.mul_le_mul_right _ short)

end LinearMatroid.ThinPaths
