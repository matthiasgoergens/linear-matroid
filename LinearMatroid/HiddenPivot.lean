import LinearMatroid.Posterior

/-! A pivot comparison asks whether its block is the hidden last one.
The null state is indistinguishable from any untested block. -/
namespace LinearMatroid.HiddenPivot

variable {α : Type}
inductive Search (α : Type) where
  | stop
  | ask (i : α) (yes no : Search α)

def path : Search α → List α
  | .stop => []
  | .ask i _ no => i :: path no

def run [DecidableEq α] (s : Option α) : Search α → List Bool
  | .stop => []
  | .ask i yes no =>
    if s = some i then true :: run s yes else false :: run s no

theorem same [DecidableEq α] (t : Search α) (i : α) :
    run (some i) t = run none t ↔ i ∉ path t := by
  induction t with
  | stop => simp [run,path]
  | ask a yes no _ ih =>
    by_cases h : i = a <;> simp [run,path,h,ih]

theorem cost [DecidableEq α] (t : Search α) (tested : List α)
    (nd : tested.Nodup) (sub : tested ⊆ path t) :
    tested.length ≤ (run none t).length := by
  have eq : (run none t).length = (path t).length := by
    clear sub
    induction t with
    | stop => rfl
    | ask a yes no _ ih => simp [run,path,ih]
  rw [eq]
  exact nd.length_le_of_subset sub

/-- Work coordinatewise. After grouping by transcript, the mean
squared movement equals the change in squared distance to any fixed
centre. The linear terms cancel by the mean law. -/
theorem centre (q p c : Rat) :
    (q-p)*(q-p) = (q-c)*(q-c) - (p-c)*(p-c) - 2*(p-c)*(q-p) := by
  grind

/-- The coordinatewise range of probability vectors bounds their
squared distance by the sum of absolute differences. -/
theorem square (x y : Rat) (a : 0 ≤ x) (b : x ≤ 1)
    (c : 0 ≤ y) (d : y ≤ 1) :
    (x-y)*(x-y) ≤ max (x-y) (y-x) := by
  by_cases h : x ≤ y
  · have := Rat.mul_le_mul_of_nonneg_left (show y-x ≤ 1 by grind)
      (show 0 ≤ y-x by grind)
    grind
  have := Rat.mul_le_mul_of_nonneg_left (show x-y ≤ 1 by grind)
    (show 0 ≤ x-y by grind)
  grind

/-- The cost under the null state alone pays for the gain. -/
theorem rate (m tests hit gain cost : Rat) (pos : 0 ≤ m)
    (prob : 2*m*hit = tests) (diam : gain ≤ 2*hit) (pay : tests ≤ 2*cost) :
    m*gain ≤ 2*cost := by
  have := Rat.mul_le_mul_of_nonneg_left diam pos
  grind

/-- Joint masses a,b of one transcript with pivot winning and losing.
The posterior's weighted squared movement is bounded by the absolute
difference of these masses divided by four. -/
theorem transcript (a b q : Rat) (lo : 0 ≤ q) (hi : q ≤ 1)
    (posterior : (a+b)*q = a) :
    4*(a+b)*(q-1/2)*(q-1/2) ≤ max (a-b) (b-a) := by
  have eq : 4*(a+b)*(q-1/2)*(q-1/2) = (a-b)*(2*q-1) := by
    grind
  by_cases h : b ≤ a
  · have := Rat.mul_le_mul_of_nonneg_left (show 2*q-1 ≤ 1 by grind)
      (show 0 ≤ a-b by grind)
    grind
  have := Rat.mul_le_mul_of_nonneg_left (show 1-2*q ≤ 1 by grind)
    (show 0 ≤ b-a by grind)
  grind

end LinearMatroid.HiddenPivot

namespace LinearMatroid.HiddenPivot
variable {α : Type}

/-- A null-path comparison has either no exceptional block or one.
At a branch, cover the alternative transcripts by adding at most that
block to the cover for the null child. -/
inductive Coupled (α : Type) where
  | leaf
  | branch (null : Bool) (hidden : α → Bool)
      (unique : ∀ i j, hidden i ≠ null → hidden j ≠ null → i = j)
      (yes no : Coupled α)

def trace (s : Option α) : Coupled α → List Bool
  | .leaf => []
  | .branch b f _ yes no =>
    let ans := s.elim b f
    ans :: (if ans then trace s yes else trace s no)

theorem cover (t : Coupled α) :
    ∃ bad : List α, bad.length ≤ (trace none t).length ∧
      ∀ i, trace (some i) t ≠ trace none t → i ∈ bad := by
  induction t with
  | leaf => exact ⟨[], by simp [trace]⟩
  | branch b f unique yes no ihy ihn =>
    let child := if b then yes else no
    have ih : ∃ bad : List α, bad.length ≤ (trace none child).length ∧
        ∀ i, trace (some i) child ≠ trace none child → i ∈ bad := by
      unfold child
      split <;> assumption
    obtain ⟨bad,h,mem⟩ := ih
    have eq : trace none (.branch b f unique yes no) = b :: trace none child := by
      cases b <;> simp [trace,child]
    have pass (i : α) (same : f i = b)
        (diff : trace (some i) (.branch b f unique yes no) ≠ b :: trace none child) :
        i ∈ bad := by
      apply mem
      intro he
      apply diff
      rw [← he]
      cases b <;> simp [trace,child,same]
    rw [eq]
    by_cases ex : ∃ j, f j ≠ b
    · obtain ⟨j,hj⟩ := ex
      refine ⟨j::bad,by simp [h],fun i d => ?_⟩
      by_cases a : f i = b
      · exact List.mem_cons_of_mem _ (pass i a d)
      · exact List.mem_cons.mpr (.inl (unique i j a hj))
    · exact ⟨bad,by simp; omega,fun i => pass i (by grind)⟩

end LinearMatroid.HiddenPivot
