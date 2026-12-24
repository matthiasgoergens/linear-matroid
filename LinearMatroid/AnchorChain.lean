import LinearMatroid.Cover

/-! One threshold at a time. Factor i contributes labels from a fixed
cheap prefix. Its local winners count the rank in the contracted minor.
The cumulative rank before i is the quota before adding its winners. -/
namespace LinearMatroid.AnchorChain
open Classical

structure Factor where
  before : Nat
  labels : Nat
  winners : Nat
  valid : winners ≤ labels

/-- Nested quota scan, run from the first block to the last. -/
def scan : Nat → List Factor → Nat
  | a, [] => a
  | a, s::ss => scan (min (a + (s.labels - s.winners)) s.before + s.winners) ss

/-- Lower envelope of the initial term and all factor terms.
The first argument is the cost for the initial term before adding the
remaining labels. -/
def envelope : Nat → List Factor → Nat
  | a, [] => a
  | a, s::ss => min (a + s.labels + (ss.map Factor.labels).sum)
      (envelope (s.before + s.winners) ss)

theorem change (ss : List Factor) (a b : Nat) :
    envelope (min a b) ss =
      min (a + (ss.map Factor.labels).sum) (envelope b ss) := by
  cases ss with
  | nil => simp [envelope]
  | cons s t =>
    simp only [envelope,List.map,List.sum_cons]
    omega

theorem compile (ss : List Factor) (a : Nat) : scan a ss = envelope a ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons s t ih =>
    rw [scan, ih]
    have h := s.valid
    rw [show min (a + (s.labels - s.winners)) s.before + s.winners =
        min (a + s.labels) (s.before + s.winners) by omega, change]
    rfl

/-- Translate equality on every suffix in expensive-first order into
identity of the selected labels. -/
theorem same {α : Type} (xs : List α) (A B : Mask α)
    (eq : ∀ t, (∃ p, xs = p ++ t) → sizeOfMask A t = sizeOfMask B t)
    (x : α) (mem : x ∈ xs) : A x ↔ B x := by
  obtain ⟨l,r,e⟩ := List.append_of_mem mem
  have a := eq (x::r) ⟨l,e⟩
  have b := eq r ⟨l++[x], by simp [e]⟩
  simp only [sizeOfMask,tally] at a b
  by_cases u : A x <;> by_cases v : B x <;> simp [u,v] at a ⊢ <;> omega

/-- Between two anchors, q is the rank difference, f the relative quota.
The central q-set has c labels inside the intermediate set. A prefix
has i inside and o outside. If the central set passes the quota, the
intermediate term cannot improve on both endpoint terms. -/
theorem prune (q f c i o : Nat) (pass : c ≤ f)
    (nested : i ≤ c ∨ q ≤ c + o) : min (i+o) q ≤ f + o := by
  omega

/-- Two conflicting interior sets cannot both survive when the sum of
their relative quotas covers q plus their overlap minus one. -/
theorem fork (q f g a b overlap : Nat)
    (count : a+b ≤ q+overlap) (sep : q+overlap ≤ f+g+1)
    (ha : f < a) : b ≤ g := by
  omega

end LinearMatroid.AnchorChain
