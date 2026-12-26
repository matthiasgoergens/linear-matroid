import LinearMatroid.InversionMatch

/-! Moving canonical dots along a quotient and accounting for one cut. -/
namespace LinearMatroid.QuotientPaths
open InversionMatch
variable {α : Type} {L M : Rank α} {p q : Order α} {x y u v : α}

def Dominates (M L : Rank α) : Prop :=
  ∀ (S : Mask α) (a : α), L.r S < L.r (add a S) → M.r S < M.r (add a S)

theorem later (h : Dominates M L) (a : dot L p q x y)
    (b : dot M p q x v) : q.pos y ≤ q.pos v := by
  apply Nat.le_of_not_gt
  intro lt
  exact b.2 (earlier lt (h _ _ a.1))

theorem shift (h : Dominates M L) (a : dot L p q x y)
    (b : dot L p q u v) (c : dot M p q u y) (ne : x ≠ u) :
    p.pos x < p.pos u ∧ q.pos v < q.pos y := by
  refine ⟨Nat.lt_of_le_of_ne (later h (transpose a) (transpose c))
    (fun e => ne (p.inj e)), Nat.lt_of_le_of_ne (later h b c) ?_⟩
  intro e
  have eq := q.inj e
  subst v
  exact ne (unique (transpose a) (transpose b))

theorem forward (a : dot L p q x y) (b : dot L p q u v)
    (nx : x ≠ y) (nu : u ≠ v) (hp : p.pos x ≤ p.pos u)
    (hq : q.pos v ≤ q.pos y) : p.pos x < p.pos v ∧ q.pos v < q.pos x :=
  ⟨Nat.lt_of_le_of_lt hp (direction (transpose b) (Ne.symm nu)),
   Nat.lt_of_le_of_lt hq (direction a nx)⟩

-- A path begins at a bit s. The list contains its successive destinations.
def bit (s : Bool) : Int := if s then 1 else 0

def flow (s : Bool) : List Bool → Int
  | [] => 0
  | t :: ts => bit t - bit s + flow t ts

theorem prefixBound (s : Bool) (ts : List Bool) :
    0 ≤ bit s + flow s ts ∧ bit s + flow s ts ≤ 1 := by
  induction ts generalizing s with
  | nil => cases s <;> decide
  | cons t ts ih =>
    have := ih t
    rw [flow]
    omega

theorem constantPath (s : Bool) (ts : List Bool) (h : ∀ t ∈ ts, t = s) :
    flow s ts = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have := h t (by simp)
    subst t
    simp [flow, ih (fun z hz => h z (by simp [hz]))]

-- Bits of a row path record membership in the row side of the cut.
-- For a column path use membership in the complement instead.
structure Trace where
  start : Bool
  steps : List Bool
  take : Nat

def charge (t : Trace) : Nat :=
  if t.start then 0 else if true ∈ t.steps then 1 else 0

def net (t : Trace) := flow t.start (t.steps.take t.take)

theorem totalBound (ts : List Trace) :
    (ts.map net).sum ≤ ((ts.map charge).sum : Nat) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have lim := (prefixBound t.start (t.steps.take t.take)).2
    have one : net t ≤ (charge t : Int) := by
      unfold net charge
      split
      · rename_i h
        simp [bit, h] at lim ⊢
        omega
      · rename_i h
        split
        · simp [bit, h] at lim ⊢
          omega
        · rename_i h'
          rw [constantPath]
          · simp
          intro z hz
          have mem := List.mem_of_mem_take hz
          cases z
          · simp [h]
          · exact False.elim (h' mem)
    simp only [List.map_cons, List.sum_cons, Int.natCast_add]
    omega

-- The same cut isolates a cell for every choice of downset.
def count (f : α → Bool) (xs : List α) := (xs.map (fun x => bit (f x))).sum

theorem isolate (r c e : α → Bool) (xs : List α)
    (cut : ∀ x ∈ xs, bit (r x) - bit (c x) = bit (e x)) :
    count e xs = count r xs - count c xs := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
    have a := cut x (by simp)
    have b := ih (fun z hz => cut z (by simp [hz]))
    unfold count at *
    simp only [List.map_cons, List.sum_cons]
    omega

theorem forestDeficit (r c e : α → Bool) (xs ys : List α) (paths : List Trace)
    (cut : ∀ x ∈ xs ++ ys, bit (r x) - bit (c x) = bit (e x))
    (routing : count r ys - count r xs - (count c ys - count c xs) =
      (paths.map net).sum) :
    count e ys - count e xs ≤ ((paths.map charge).sum : Nat) := by
  rw [isolate r c e ys (fun z hz => cut z (List.mem_append_right _ hz)),
      isolate r c e xs (fun z hz => cut z (List.mem_append_left _ hz))]
  have := totalBound paths
  omega
end LinearMatroid.QuotientPaths
