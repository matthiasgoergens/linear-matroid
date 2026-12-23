import LinearMatroid.Decision

/-! Static views with globally destructive deletion. Each occurrence has
one identity. A view contains the still-live members of its support.
A request is the support of the handle used for that pop. -/
namespace LinearMatroid.Shared
open Offline

abbrev Requests := List Test

def meld (a b : Test) : Test := fun x => a x || b x

/-- Remove the first eligible entry, preserving the order of all others. -/
def removeFirst {α : Type} (eligible : α → Bool) : List α → List α
  | [] => []
  | x::xs => if eligible x then xs else x :: removeFirst eligible xs

/-- The live labels are listed in increasing priority order. -/
def survivors : Requests → IDs → IDs
  | [], xs => xs
  | r::rs, xs => survivors rs (removeFirst r xs)

/-- Process labels from cheapest to dearest. Give each label to the
earliest unfilled request containing it. Keep it if there is none. -/
def allocate : IDs → Requests → IDs
  | [], _ => []
  | x::xs, rs =>
    let eligible := fun r : Test => r x
    let rest := allocate xs (removeFirst eligible rs)
    if rs.any eligible then rest else x :: rest

private theorem head (x : Nat) (xs : IDs) (rs : Requests) :
    survivors rs (x::xs) =
      let eligible := fun r : Test => r x
      let rest := survivors (removeFirst eligible rs) xs
      if rs.any eligible then rest else x :: rest := by
  induction rs generalizing xs with
  | nil => rfl
  | cons r rs ih =>
    cases e : r x <;> simp [survivors,removeFirst,e,ih]

theorem transpose (rs : Requests) (xs : IDs) :
    survivors rs xs = allocate xs rs := by
  induction xs generalizing rs with
  | nil =>
    induction rs with
    | nil => rfl
    | cons r rs ih => exact ih
  | cons x xs ih => rw [head,allocate]; simp only [ih]

/-- To check the freedom of an arbitrary pop, remove one live label
from each requested view. The output is the remaining live list. -/
inductive Legal : Requests → IDs → IDs → Prop where
  | done (xs : IDs) : Legal [] xs xs
  | pop {r : Test} {rs : Requests} {x : Nat} {xs out : IDs} :
      x ∈ xs → r x = true → Legal rs (xs.erase x) out → Legal (r::rs) xs out
  | empty {r : Test} {rs : Requests} {xs out : IDs} :
      (∀ x ∈ xs, r x = false) → Legal rs xs out → Legal (r::rs) xs out

def single (i : Nat) : Test := fun x => decide (x = i)

/-- Pool two singletons, pop, return to the first singleton and pop.
An empty pop has no effect. -/
def variableSize : Requests := [meld (single 0) (single 1), single 0]

theorem different_sizes :
    survivors variableSize [0,1] = [1] ∧ survivors variableSize [1,0] = [] := by decide

/-- A contains cheap and dear, B contains middle. Pop from A ∪ B,
then from A. The second request always has an eligible item. -/
def nested : Requests :=
  let a := meld (single 0) (single 2)
  [meld a (single 1), a]

theorem greedy_fails :
    survivors nested [0,1,2] = [1] ∧ Legal nested [0,1,2] [2] ∧
    (survivors nested [0,1,2]).sum < [2].sum := by
  refine ⟨by decide,?_,by decide⟩
  exact .pop (x:=1) (by decide) (by decide)
    (.pop (x:=0) (by decide) (by decide) (.done _))

end LinearMatroid.Shared
