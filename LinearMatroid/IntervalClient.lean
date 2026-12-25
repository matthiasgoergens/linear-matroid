import LinearMatroid.TriggerSweep

namespace LinearMatroid.IntervalClient

/-- If the actual slot lies between the tested quantiles and they
lie in the terminal interval, every requested comparison is settled. -/
theorem done (L U slot a b t : Nat)
    (la : L ≤ a) (bu : b ≤ U) (left : a ≤ slot) (right : slot ≤ b)
    (asked : t ≤ L ∨ U < t) :
    (t ≤ a ∨ b < t) ∧ (slot < t ↔ b < t) := by omega

/-- If both comparison answers have mass at least 7/8, the two
quantile events and the answers intersect on at least 1/4.
All masses are scaled by the same denominator. -/
theorem cover (n la bu left right finish : Nat)
    (lower : 3*n ≤ 4*la) (upper : 3*n ≤ 4*bu)
    (l : 7*n ≤ 8*left) (r : 7*n ≤ 8*right)
    (union : la+bu+left+right ≤ 3*n+finish) :
    n ≤ 4*finish := by omega

/-- A finite partition of calls into two information cases and one
completion case. A forced answer with probability at most 7/8
contributes more than 1/8 bit, on at least a quarter of the mass. -/
theorem bill (left right cover tests slots entropy : Nat)
    (info : left+right ≤ 32*entropy)
    (finish : cover ≤ 4*slots)
    (cost : tests ≤ 3*(left+right+cover)) :
    tests ≤ 96*entropy + 12*slots := by omega

/-- A deterministic client's entire reply string can be replayed by
any slots inside its final intervals. -/
inductive Client (α : Type) where
  | stop
  | ask (label : α) (t : Nat) (yes no : Client α)

variable {α : Type}

def run (x : α → Nat) : Client α → List Bool
  | .stop => []
  | .ask y t yes no =>
    if x y < t then true :: run x yes else false :: run x no

def consistent (x lo hi : α → Nat) : Client α → Prop
  | .stop => True
  | .ask y t yes no =>
    if x y < t then hi y < t ∧ consistent x lo hi yes
    else t ≤ lo y ∧ consistent x lo hi no

theorem replay (x z lo hi : α → Nat) (c : Client α)
    (ok : consistent x lo hi c) (inside : ∀ y, lo y ≤ z y ∧ z y ≤ hi y) :
    run x c = run z c := by
  induction c with
  | stop => rfl
  | ask y t yes no a b =>
    have := inside y
    by_cases h : x y < t
    · simp only [consistent,h,ite_true] at ok
      simp [run,h,show z y < t by omega,a ok.2]
    · simp only [consistent,h,ite_false] at ok
      simp [run,h,show ¬z y < t by omega,b ok.2]

end LinearMatroid.IntervalClient

namespace LinearMatroid.IntervalClient

/-- In the direction of the majority, rank zero represents an opposing
record and positive ranks are the distances of supporting endpoints
from the request, plus one.  Pick a weighted upper third. -/
theorem pivot (mass : Nat → Nat) (maxRank W : Nat)
    (positive : 0 < W) (support : W ≤ 2 * mass 1)
    (bound : mass (maxRank+1) = 0) :
    ∃ s, 1 ≤ s ∧ s ≤ maxRank ∧ W ≤ 3 * mass s ∧ 3 * mass (s+1) < W := by
  suffices ∀ i k, i + k = maxRank + 1 → 1 ≤ i → W ≤ 3 * mass i →
      ∃ s, 1 ≤ s ∧ s ≤ maxRank ∧ W ≤ 3 * mass s ∧ 3 * mass (s+1) < W by
    exact this 1 maxRank (by omega) (by omega) (by omega)
  intro i k
  induction k generalizing i with
  | zero =>
    intro h _ hi
    simp only [Nat.add_zero] at h
    rw [h,bound] at hi
    omega
  | succ k ih =>
    intro h pos hi
    by_cases next : W ≤ 3 * mass (i+1)
    · exact ih (i+1) (by omega) (by omega) next
    · exact ⟨i,pos,by omega,hi,by omega⟩

/-- A miss kills the inclusive tail. On a hit only the strict tail
can retain full weight. All quantities use common integer units. -/
theorem contraction (W incl strict after : Nat)
    (large : W ≤ 3 * incl) (small : 3 * strict < W)
    (update : after + incl ≤ W ∨ 2 * after ≤ W + strict) :
    3 * after ≤ 2 * W := by omega

/-- A paid hit settles this direction forever for the discounted
record. Reflect the chain to use this for upper endpoints. -/
theorem settle (cache t s endpoint slot u : Nat)
    (ask : cache < t) (supports : t ≤ endpoint)
    (discount : endpoint ≤ s) (hit : s ≤ slot) (later : u ≤ endpoint) :
    cache < endpoint ∧ u ≤ s ∧ u ≤ slot := by omega

theorem budget (k w : Nat) (W : Nat → Nat)
    (survive : w ≤ W k) (steps : ∀ i, i < k → 3 * W (i+1) ≤ 2 * W i) :
    3^k * w ≤ 2^k * W 0 := by
  apply Nat.le_trans (Nat.mul_le_mul_left (3^k) survive)
  clear survive w
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = 3^k * (3 * W (k+1)) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ 3^k * (2 * W k) := Nat.mul_le_mul_left _ (steps k (by omega))
      _ = 2 * (3^k * W k) := by rw [Nat.mul_left_comm]
      _ ≤ 2 * (2^k * W 0) := Nat.mul_le_mul_left _ (ih (fun i h => steps i (by omega)))
      _ = _ := by rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc]

end LinearMatroid.IntervalClient

namespace LinearMatroid.IntervalClient

/-- A retirement either recovers the admission or forces a rare
pretest. If the row was still active at s, recovery needs rollback. -/
theorem rollback (slot s t u : Nat) (early : slot < s)
    (late : s < t) (retire : slot < u) :
    (u ≤ s ∧ u < t) ∨ (s < u ∧ slot < u - 1) := by omega

/-- Scaled expected counts. D residual misses, A recovered misses.
If the repair budget fails, both kinds must coexist. -/
theorem obstruction (n D A J R T : Nat)
    (force : 2^20*D ≤ 8*n + J + 2*(D+A))
    (weighted : 2^32*R ≤ 8*n + J + 2*D)
    (patch : J ≤ 2*(R+T)) (tiny : 2^24*T ≤ n)
    (fail : n < 2^16*(R+T)) :
    2^14*n < D ∧ 500000*D < A := by omega

end LinearMatroid.IntervalClient
