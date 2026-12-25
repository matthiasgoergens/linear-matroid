import Std

/-! Coordinates are anchor indices. A bracket (a,b) covers gaps a,...,b-1. -/
namespace LinearMatroid.Bracket

structure Step (B : Nat → Nat → Prop) (i j : Nat) : Prop where
  progress : i < j
  source : j = i+1 ∨ ∃ a, a ≤ i ∧ B a j
  longest : ∀ a b, B a b → a ≤ i → i < b → b ≤ j

theorem exists_step {B : Nat → Nat → Prop} {i n : Nat} (hi : i < n)
    (bound : ∀ a b, B a b → b ≤ n) : ∃ j ≤ n, Step B i j := by
  classical
  suffices ∀ k, i < k → ∃ j ≤ k, Step (fun a b => B a b ∧ b ≤ k) i j by
    obtain ⟨j,hj,h⟩ := this n hi
    exact ⟨j,hj,h.progress,h.source.imp_right (by grind),
      fun a b hab => h.longest a b ⟨hab,bound a b hab⟩⟩
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro hik
    by_cases h : ∃ a, a ≤ i ∧ B a (k+1)
    · exact ⟨k+1,Nat.le_refl _,hik,Or.inr (by grind),by grind⟩
    by_cases e : i = k
    · exact ⟨k+1,Nat.le_refl _,hik,Or.inl (by omega),by grind⟩
    obtain ⟨j,hj,hstep⟩ := ih (by omega)
    refine ⟨j,by omega,hstep.progress,hstep.source.imp_right (by grind),?_⟩
    intro a b hab hai hib
    exact hstep.longest a b ⟨hab.1,by grind⟩ hai hib

/-- If a step ends inside the bracket, the next covers the rest. -/
theorem two {B : Nat → Nat → Prop} {j k a b : Nat}
    (t : Step B j k) (h : B a b) (aj : a < j) : b ≤ k := by
  have := t.progress
  have := t.longest a b h (by omega)
  omega

/-- Even a unit step meeting a bracket has a supporting bracket. -/
theorem covered {B : Nat → Nat → Prop} {i j a b : Nat}
    (s : Step B i j) (h : B a b) (aj : a < j) (ib : i < b) :
    ∃ l, l ≤ i ∧ B l j := by
  rcases s.source with e|r
  · have := s.longest a b h (by omega) ib
    exact ⟨a,by omega,by rwa [show j = b by omega]⟩
  · exact r

/-- Counts in common integer units of expectation. -/
theorem attempts (n tries defer stale retry : Nat)
    (flow : tries ≤ n + stale + retry) (once : defer ≤ tries)
    (drop : 20 * stale ≤ defer) (bad : 5 * retry ≤ defer) :
    3 * tries ≤ 4 * n := by omega

theorem bill (n tries rounds informative comparisons : Nat)
    (a : 3 * tries ≤ 4 * n) (p : rounds ≤ 4 * (tries + informative))
    (cost : comparisons ≤ 4 * rounds + tries) :
    comparisons ≤ 23 * n + 16 * informative := by omega

end LinearMatroid.Bracket

namespace LinearMatroid.Bracket

/-- Fix one residue class of blocks. Count the labels forecast before x.
Remove later false positives and restore earlier false negatives. -/
theorem score (before inside after missed withinVotes laterVotes votes : Nat)
    (loss : missed ≤ before) (gain : laterVotes ≤ after)
    (own : withinVotes < inside)
    (count : votes = before - missed + withinVotes + laterVotes) :
    before ≤ votes + missed - laterVotes ∧
    votes + missed - laterVotes < before + inside ∧
    votes + missed - laterVotes < before + inside + after := by omega

theorem unique_block (p m q s : Nat) (sep : p + m ≤ q)
    (left : s < p + m) (right : q ≤ s) : False := by omega

/-- The total of the two counters over a colour counts each
cross-block upset twice. Unary packets include two terminators. -/
theorem packet (n missed later errors : Nat) (hm : missed = errors)
    (hl : later = errors) : 2*n + missed + later = 2*(n+errors) := by omega

end LinearMatroid.Bracket
