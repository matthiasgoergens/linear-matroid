import Std

/-!
A restriction cover can be chosen *after* the weights are known.
Lists are in descending order of weight: the tail contains the cheaper items.
Predicates are masks on a common ground type. No enumerability or weight
arithmetic is needed. With duplicate entries counts are per occurrence.
-/
namespace LinearMatroid
open Classical
noncomputable section
variable {α : Type}

abbrev Mask (α : Type) := α → Prop
def Sub (A B : Mask α) := ∀ x, A x → B x
def add (x : α) (A : Mask α) : Mask α := fun y => y = x ∨ A y
def seen (A : Mask α) (xs : List α) : Mask α := fun y => y ∈ xs ∧ A y

/-- Unit marginal and diminishing returns form the rank interface.
Only ranks on finite supports are used. -/
structure Rank (α : Type) where
  r : Mask α → Nat
  zero : r (fun _ => False) = 0
  step (x : α) (A : Mask α) : r A ≤ r (add x A) ∧ r (add x A) ≤ r A + 1
  diminish (x : α) (A B : Mask α) : Sub A B →
    r (add x B) + r A ≤ r (add x A) + r B

theorem Rank.smaller {M : Rank α} {x : α} {A B : Mask α}
    (h : Sub A B) (hx : M.r B < M.r (add x B)) : M.r A < M.r (add x A) := by
  have := M.diminish x A B h
  omega

def takeItem (M : Rank α) (A : Mask α) (x : α) (tail : List α) : Prop :=
  A x ∧ M.r (seen A tail) < M.r (add x (seen A tail))

theorem restrict_take {M : Rank α} {A B : Mask α} {x : α} {t : List α}
    (h : Sub A B) (hx : A x) (hb : takeItem M B x t) : takeItem M A x t :=
  ⟨hx, Rank.smaller (fun y hy => ⟨hy.1, h y hy.2⟩) hb.2⟩

/-- Count occurrences satisfying a test, with access to the cheaper suffix. -/
def tally (P : α → List α → Prop) : List α → Nat
  | [] => 0
  | x :: t => (if P x t then 1 else 0) + tally P t

def sizeOfMask (S : Mask α) := tally (fun x _ => S x)

theorem greedy_rank (M : Rank α) (A : Mask α) (xs : List α) :
    tally (takeItem M A) xs = M.r (seen A xs) := by
  induction xs with
  | nil =>
    have he : seen A [] = fun _ => False := by funext y; simp [seen]
    rw [he, M.zero]; rfl
  | cons x t ih =>
    rw [tally, ih]
    by_cases hx : A x
    · have he : seen A (x :: t) = add x (seen A t) := by
        funext y
        simp only [seen, List.mem_cons, add]
        by_cases h : y = x
        · subst y; simp [hx]
        · simp [h]
      rw [he]
      simp only [takeItem, hx, true_and]
      have := M.step x (seen A t)
      split <;> omega
    · have he : seen A (x :: t) = seen A t := by
        funext y
        simp only [seen, List.mem_cons]
        by_cases h : y = x
        · subst y; simp [hx]
        · simp [h]
      simp [he, takeItem, hx]

/-- One local computation on 'domain' keeps a candidate mask 'keep'. -/
structure Test (α : Type) where
  domain : Mask α
  keep : Mask α

def Sound (M : Rank α) (q : Test α) (xs : List α) :=
  ∀ x t, (∃ pre, xs = pre ++ x :: t) → takeItem M q.domain x t → q.keep x

def survives (qs : List (Test α)) : Mask α :=
  fun x => ∀ q ∈ qs, q.domain x → q.keep x

def allItems : Mask α := fun _ => True

theorem cover_safe {M : Rank α} {qs : List (Test α)} {xs : List α}
    (ok : ∀ q ∈ qs, Sound M q xs) {x : α} {t : List α}
    (pos : ∃ pre, xs = pre ++ x :: t) (hx : takeItem M allItems x t) :
    survives qs x := by
  intro q hq hd
  exact ok q hq x t pos (restrict_take (fun _ _ => trivial) hd hx)

def extra (M : Rank α) (q : Test α) (xs : List α) :=
  tally (fun x t => q.domain x ∧ q.keep x ∧ ¬takeItem M q.domain x t) xs

def charge (M : Rank α) (qs : List (Test α)) (xs : List α) :=
  (qs.map fun q => M.r (seen q.domain xs) + extra M q xs).sum

/-- A weighted cover gives each occurrence at least k tests. Repetitions
implement integer weights. The case k=1 includes ordinary partitions. -/
def multiplicity (qs : List (Test α)) (x : α) :=
  sizeOfMask (fun q : Test α => q.domain x) qs

private theorem head_charge (M : Rank α) (qs : List (Test α)) (x : α)
    (t : List α) (hs : survives qs x) :
    multiplicity qs x + charge M qs t ≤ charge M qs (x :: t) := by
  induction qs with
  | nil => simp [multiplicity, sizeOfMask, tally, charge]
  | cons q qs ih =>
    have hi := ih (fun p hp => hs p (List.mem_cons_of_mem _ hp))
    have hq : (if q.domain x then 1 else 0) + (M.r (seen q.domain t) + extra M q t)
        ≤ M.r (seen q.domain (x :: t)) + extra M q (x :: t) := by
      rw [← greedy_rank, ← greedy_rank]
      simp only [extra, tally]
      by_cases h : q.domain x
      · have hk := hs q (by simp) h
        simp only [h, hk, true_and, ite_true]
        by_cases ht : takeItem M q.domain x t <;> simp [ht] <;> omega
      · simp [h, takeItem]
    simp only [multiplicity, sizeOfMask, tally, charge, List.map_cons, List.sum_cons] at hi ⊢
    omega

theorem cover_bound (M : Rank α) (qs : List (Test α)) (xs : List α) (k : Nat)
    (cover : ∀ x ∈ xs, k ≤ multiplicity qs x) :
    k * sizeOfMask (survives qs) xs ≤ charge M qs xs := by
  induction xs with
  | nil => simp [sizeOfMask, tally]
  | cons x t ih =>
    have hi := ih (fun y hy => cover y (List.mem_cons_of_mem _ hy))
    have hc := cover x (by simp)
    change k * ((if survives qs x then 1 else 0) + sizeOfMask (survives qs) t) ≤ _
    split
    · rename_i h
      have hh := head_charge M qs x t h
      rw [Nat.mul_add, Nat.mul_one]
      omega
    · simp only [Nat.zero_add]
      apply Nat.le_trans hi
      rename_i hn
      clear hi hc ih cover hn
      induction qs with
      | nil => exact Nat.le_refl _
      | cons q qs ihq =>
        simp only [charge, List.map_cons, List.sum_cons] at ihq ⊢
        apply Nat.add_le_add _ ihq
        rw [← greedy_rank, ← greedy_rank]
        simp only [extra, tally]
        omega

end
end LinearMatroid
