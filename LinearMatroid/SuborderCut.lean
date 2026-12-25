import Std

/-! The fair cut inequality for a submodular table. Rat is used for
the linear inequalities. Each list position is a distinct report. -/
namespace LinearMatroid.SuborderCut
variable {α : Type}
abbrev Table (α : Type) := List α → Rat

/-- Expected value on a uniform subsequence. -/
def mean (f : Table α) : List α → Rat
  | [] => f []
  | i::xs => (mean f xs + mean (fun s => f (i::s)) xs) / 2

/-- Sum of the expected conditional entropies of omitted reports,
conditioning on the retained reports. -/
def outside (f : Table α) : List α → Rat
  | [] => 0
  | i::xs => (outside f xs + outside (fun s => f (i::s)) xs +
      (mean (fun s => f (i::s)) xs - mean f xs)) / 2

def DR (f : Table α) := ∀ a i s,
    f (a ++ i::s) - f (a ++ s) ≤ f (a ++ [i]) - f a

theorem gap (f g : Table α) (c : Rat) (h : ∀ s, g s - f s ≤ c) (xs : List α) :
    mean g xs - mean f xs ≤ c := by
  induction xs generalizing f g with
  | nil => exact h []
  | cons i xs ih =>
    have a := ih f g h
    have b := ih (fun s => f (i::s)) (fun s => g (i::s)) (fun s => h (i::s))
    simp only [mean]
    grind

theorem bound (f : Table α) (h : DR f) (xs : List α) :
    outside f xs ≤ mean f xs - f [] := by
  induction xs generalizing f with
  | nil => simp only [outside,mean]; grind
  | cons i xs ih =>
    have a := ih f h
    have b := ih (fun s => f (i::s)) (fun a j s => h (i::a) j s)
    have c := gap f (fun s => f (i::s)) (f [i] - f []) (fun s => h [] i s) xs
    simp only [mean,outside]
    grind

/-- Rearrange into the sum of the expected cut information and
the two directions of single-report information. -/
theorem redundancy (f : Table α) (h : DR f) (z : f [] = 0)
    (xs : List α) (marginals : Rat) :
    marginals - f xs ≤ (2*mean f xs - f xs) +
      (marginals - 2*outside f xs) := by
  have := bound f h xs
  grind

/-- First reveal both sides of a local batch, then the interleaving.
localA and localB are the two conditional cross terms in the
chain-rule expansion of the initial potential. -/
theorem spend (before after localA localB shared residual extra : Rat)
    (expansion : before = shared + localA + localB + residual)
    (left : 0 ≤ localA) (right : 0 ≤ localB)
    (word : after ≤ residual + extra) :
    shared + after ≤ before + extra := by grind

end LinearMatroid.SuborderCut
