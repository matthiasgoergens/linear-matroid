import Std

namespace LinearMatroid.SlotLayers

structure Job where
  l : Nat
  r : Nat

def inside (a b : Nat) (j : Job) : Bool := decide (a ≤ j.l ∧ j.r ≤ b)
def across (a b : Nat) (j : Job) : Bool := decide (j.l < a ∧ b < j.r)
def early (a : Nat) (j : Job) : Bool := decide (j.l < a)
def late (b : Nat) (j : Job) : Bool := decide (b < j.r)

theorem countJobs (js : List Job) (a b : Nat) :
    js.countP (inside a b) + js.countP (early a) + js.countP (late b) =
      js.length + js.countP (across a b) := by
  induction js with
  | nil => simp
  | cons j js ih =>
    by_cases l : a ≤ j.l <;> by_cases r : j.r ≤ b <;>
      simp [inside, early, late, across, l, r,
        show (j.l < a) = (¬ a ≤ j.l) by simp,
        show (b < j.r) = (¬ j.r ≤ b) by simp] at * <;> omega

def left (a x : Nat) : Bool := decide (x < a)
def right (b x : Nat) : Bool := decide (b ≤ x)
def mid (a b x : Nat) : Bool := decide (a ≤ x ∧ x < b)

theorem countSlots (xs : List Nat) {a b : Nat} (h : a ≤ b) :
    xs.countP (mid a b) + xs.countP (left a) + xs.countP (right b) = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases l : x < a <;> by_cases r : b ≤ x <;> try omega
    all_goals
      simp [mid, left, right, l, r,
        show (a ≤ x) = (¬ x < a) by simp,
        show (x < b) = (¬ b ≤ x) by simp] at * <;> omega

/-- If an interval contains a fresh job then no processed job can
strictly overhang both ends. -/
theorem noOverhang (js : List Job) (j : Job)
    (minimal : ∀ i ∈ js, ¬ (i.l < j.l ∧ j.r < i.r))
    {a b : Nat} (l : a ≤ j.l) (r : j.r ≤ b) :
    js.countP (across a b) = 0 := by
  induction js with
  | nil => simp
  | cons i js ih =>
    have h := minimal i List.mem_cons_self
    have e : across a b i = false := by simp [across]; omega
    simp [e, ih (fun i hi => minimal i (List.mem_cons_of_mem _ hi))]

/-- All Hall tests for the enlarged schedule, given the old tests,
preservation of occupied slots and the two endpoint bounds. -/
theorem hall (old fresh : List Job) (used total : List Nat)
    (minimal : ∀ j ∈ fresh, ∀ i ∈ old ++ fresh, ¬ (i.l < j.l ∧ j.r < i.r))
    (size : total.length = (old ++ fresh).length)
    (lower : ∀ b, total.countP (right b) ≤ (old ++ fresh).countP (late b))
    (upper : ∀ a, total.countP (left a) ≤ (old ++ fresh).countP (early a))
    {a b : Nat} (ab : a ≤ b)
    (valid : old.countP (inside a b) ≤ used.countP (mid a b))
    (keep : used.countP (mid a b) ≤ total.countP (mid a b)) :
    (old ++ fresh).countP (inside a b) ≤ total.countP (mid a b) := by
  by_cases hit : ∃ j ∈ fresh, a ≤ j.l ∧ j.r ≤ b
  · obtain ⟨j,hj,l,r⟩ := hit
    have := noOverhang _ j (minimal j hj) l r
    have := countJobs (old ++ fresh) a b
    have := countSlots total ab
    specialize lower b
    specialize upper a
    omega
  · have e : fresh.countP (inside a b) = 0 := by
      apply List.countP_eq_zero.mpr
      intro j hj
      simpa [inside] using (show ¬ (a ≤ j.l ∧ j.r ≤ b) from fun h => hit ⟨j,hj,h⟩)
    rw [List.countP_append, e]
    omega

/-- Compare the first successful stopping depth h with any depth t.
The final test succeeds, and if h > t then the test at h-1 failed.
V is the remaining sum of window lengths. -/
theorem stopping (n h t : Nat) (V : Nat → Nat)
    (decreasing : ∀ i j, i ≤ j → V j ≤ V i)
    (stop : V h ≤ (h+1)*n)
    (earlier : ∀ i, i < h → (i+1)*n < V i) :
    (h+1)*n + V h ≤ 2*((t+1)*n + V t) := by
  by_cases le : h ≤ t
  · have : (h+1)*n ≤ (t+1)*n := Nat.mul_le_mul_right n (Nat.succ_le_succ le)
    omega
  · have a := earlier (h-1) (by omega)
    have b := decreasing t (h-1) (by omega)
    rw [show h-1+1 = h by omega] at a
    rw [Nat.add_mul, Nat.one_mul] at stop
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul t, Nat.one_mul]
    omega

end LinearMatroid.SlotLayers

namespace LinearMatroid.SlotLayers

def covers (i j : Job) : Prop := i.l ≤ j.l ∧ j.r ≤ i.r
def surrounds (i j : Job) : Prop := i.l < j.l ∧ j.r < i.r
def apart (i j : Job) : Prop := i.r ≤ j.l ∨ j.r ≤ i.l

def sheltered (marked : Job → Prop) (js : List Job) (j : Job) : Prop :=
  ∃ i ∈ js, marked i ∧ covers i j

/-- When inserting an exposed job, every earlier job is inside or disjoint.
Exposed jobs are restored in reverse containment order. -/
theorem exposed {marked : Job → Prop} {js : List Job} {i j : Job}
    (hj : j ∈ js) (free : ¬ sheltered marked js j)
    (cross : ¬ apart i j → ¬ covers i j → ¬ covers j i → marked j)
    (order : covers i j → ¬ covers j i → sheltered marked js i) :
    covers j i ∨ apart i j := by
  by_cases c : covers j i
  · exact .inl c
  by_cases a : apart i j
  · exact .inr a
  exfalso
  apply free
  by_cases h : covers i j
  · obtain ⟨k,hk,m,d⟩ := order h c
    exact ⟨k,hk,m,Nat.le_trans d.1 h.1,Nat.le_trans h.2 d.2⟩
  exact ⟨j,hj,cross a h c,Nat.le_refl _,Nat.le_refl _⟩

/-- The number of occupied slots under an exposed window cannot depend
on the old assignment. -/
theorem fixedLoad (j : Job) (pairs : List (Job × Nat))
    (valid : ∀ p ∈ pairs, p.1.l ≤ p.2 ∧ p.2 < p.1.r)
    (sep : ∀ p ∈ pairs, covers j p.1 ∨ apart p.1 j) :
    (pairs.map Prod.snd).countP (mid j.l j.r) =
    (pairs.map Prod.fst).countP (inside j.l j.r) := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    have v := valid p List.mem_cons_self
    have s := sep p List.mem_cons_self
    have e : mid j.l j.r p.2 = inside j.l j.r p.1 := by
      unfold mid inside
      congr 1
      apply propext
      unfold covers apart at s
      omega
    specialize ih (fun q h => valid q (List.mem_cons_of_mem _ h))
      (fun q h => sep q (List.mem_cons_of_mem _ h))
    simp [List.countP_cons, e, ih]

/-- After removing exposed jobs and one outer layer, each survivor
has a strictly surrounding marked predecessor. -/
theorem predecessor {marked : Job → Prop} {js : List Job} {j : Job}
    (core : ∃ i, sheltered marked js i ∧ surrounds i j) :
    ∃ k ∈ js, marked k ∧ surrounds k j := by
  obtain ⟨i,⟨k,hk,m,d⟩,s⟩ := core
  exact ⟨k,hk,m,Nat.lt_of_le_of_lt d.1 s.1,Nat.lt_of_lt_of_le s.2 d.2⟩

inductive Above (marked : Job → Prop) : Nat → Job → Prop
  | zero (j) : Above marked 0 j
  | step {n i j} : Above marked n i → marked i → surrounds i j → Above marked (n+1) j

theorem roundDepth {marked : Job → Prop} {round : Nat → List Job}
    {current : Nat → Job → Prop}
    (original : ∀ t i, current t i → marked i)
    (peel : ∀ t j, j ∈ round (t+1) →
      ∃ i, sheltered (current t) (round t) i ∧ surrounds i j)
    (t : Nat) (j : Job) (h : j ∈ round t) : Above marked t j := by
  induction t generalizing j with
  | zero => exact .zero j
  | succ t ih =>
    obtain ⟨k,hk,m,s⟩ := predecessor (peel t j h)
    exact .step (ih k hk) (original t k m) s

end LinearMatroid.SlotLayers
