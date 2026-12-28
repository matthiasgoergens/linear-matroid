import LinearMatroid.Flood

/-! Recover triggered blocks from persistent degree loads. Free backward
steps need no matching, and different forward steps can use different
realisations of the same degrees. -/
namespace LinearMatroid.LoadReplay
open Flood
variable {α : Type}

def fill (E : List (α × α)) (graph : α → α → Prop)
    (active : α → Prop) (root : α) :=
  Reach graph active (fun _ => True) (fun _ => 0) 0 (possible E graph) root

theorem recover (E : List (α × α)) (graph : α → α → Prop)
    (date : α → Nat) (active : α → Prop) (root : α) (i : Nat)
    (atRoot : date root = i)
    (forward : ∀ x y, graph x y → date x ≤ date y)
    (internal : ∀ e ∈ E, date e.1 = date e.2)
    (remaining : ∀ x, active x ↔ i ≤ date x)
    (spans : ∀ v, date v = i →
      InTree (fun x y => graph x y ∧ date x = date y)
        (possible E graph) (fun _ => True) root v) (v : α) :
    fill E graph active root v ↔ date v = i := by
  apply Flood.decode graph (possible E graph) (possible E graph) active (fun _ => True)
    date (fun _ => 0) 0 i root atRoot forward remaining
    (unionSafe E graph date forward internal) (fun _ _ h => h)
    (by simp) (by simp) (fun x y => graph x y ∧ date x = date y)
    (fun _ _ h => h.1) _ v
  intro z
  refine ⟨?_, spans z⟩
  intro h
  induction h with
  | seed => exact atRoot
  | back _ e ih => exact e.2.trans ih
  | forth _ e _ ih => exact e.2.symm.trans ih

/-- Pool independent edge messages. A possible edge remains possible
when any additional feasible degrees are supplied. -/
theorem pool (E D : List (α × α)) (graph : α → α → Prop)
    (ok : ∀ e ∈ D, graph e.1 e.2) (x y : α) (h : possible E graph x y) :
    possible (E ++ D) graph x y := by
  obtain ⟨F,m,p,l,r⟩ := h
  refine ⟨F ++ D, List.mem_append_left _ m, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with a | a
    · exact p e a
    · exact ok e a
  · simpa only [List.map_append] using l.append_right (D.map Prod.fst)
  · simpa only [List.map_append] using r.append_right (D.map Prod.snd)

/-- A disjoint list of reversed pairs loses at most the size of a cover.
Choose the charged endpoint for each crossing in advance. -/
theorem lost [DecidableEq α] (pairs : List (α × α)) (charge : α × α → α)
    (cover : List α) (distinct : (pairs.map charge).Nodup)
    (hit : ∀ e ∈ pairs, charge e ∈ cover) : pairs.length ≤ cover.length := by
  have h : pairs.map charge ⊆ cover := by
    intro x hx
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp hx
    exact hit e m
  simpa using distinct.length_le_of_subset h

/-- After paying for root loads, headers and additions, absorb the
cost of all completion mask changes and discarded pairs. -/
theorem absorb (b c t r z f j extra bill : Nat)
    (scale : 16*c*(t+1) ≤ b)
    (save : b*r ≤ bill+c*(j+extra))
    (changes : j ≤ 2*(t+1)*f)
    (omitted : extra ≤ 2*t*(r+z))
    (cover : f ≤ r+z) :
    b*f ≤ 2*bill+2*b*z := by
  have a := Nat.mul_le_mul_left c changes
  have d := Nat.mul_le_mul_left c omitted
  have e := Nat.mul_le_mul_left (2*c*(t+1)) cover
  have g := Nat.mul_le_mul_right (r+z) scale
  have h := Nat.mul_le_mul_left b cover
  grind

end LinearMatroid.LoadReplay

namespace LinearMatroid.LoadReplay
variable {α : Type}

/-- If a set is closed under all backward arcs and the selected
forward arcs, it is closed under every alternative realisation.
Applied within a block, this makes reachability independent of pairing. -/
theorem invariant (graph : α → α → Prop) (E : List (α × α))
    (ok : ∀ e ∈ E, graph e.1 e.2)
    (seen : α → Prop) (back : ∀ x y, graph x y → seen y → seen x)
    (forth : ∀ e ∈ E, seen e.1 → seen e.2)
    (x y : α) (poss : Flood.possible E graph x y) (sx : seen x) : seen y := by
  classical
  let cut (v : α) : Nat := if seen v then 0 else 1
  have mono : ∀ a b, graph a b → cut a ≤ cut b := by
    intro a b h
    have := back a b h
    unfold cut
    split <;> split <;> grind
  have eq : ∀ e ∈ E, cut e.1 = cut e.2 := by
    intro e m
    have := back _ _ (ok e m)
    have := forth e m
    unfold cut
    split <;> split <;> grind
  have h := Flood.unionSafe E graph cut mono eq x y poss
  unfold cut at h
  split at h <;> split at h <;> grind

end LinearMatroid.LoadReplay

namespace LinearMatroid.LoadReplay
variable {α : Type}

/-- Re-pairing for a walk that ignores all blocks before i. Extend
the seen set by that prefix before applying the global invariant. -/
theorem invariantRemaining (graph : α → α → Prop) (E : List (α × α))
    (ok : ∀ e ∈ E, graph e.1 e.2)
    (date : α → Nat) (i : Nat)
    (forward : ∀ a b, graph a b → date a ≤ date b)
    (internal : ∀ e ∈ E, date e.1 = date e.2)
    (seen : α → Prop)
    (back : ∀ a b, graph a b → i ≤ date a → seen b → seen a)
    (forth : ∀ e ∈ E, seen e.1 → seen e.2)
    (x y : α) (poss : Flood.possible E graph x y)
    (live : i ≤ date x) (sx : seen x) : seen y := by
  have same := Flood.unionSafe E graph date forward internal x y poss
  have ext := invariant graph E ok (fun a => date a < i ∨ seen a)
    (by
      intro a b edge h
      have := forward a b edge
      by_cases ha : date a < i
      · exact Or.inl ha
      exact Or.inr (back a b edge (by omega) (h.resolve_left (by omega))))
    (by
      intro e he h
      have := internal e he
      exact h.imp (by omega) (forth e he))
    x y poss (Or.inr sx)
  exact ext.resolve_left (by omega)

end LinearMatroid.LoadReplay
