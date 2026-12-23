import LinearMatroid.FamilyRun
import LinearMatroid.SoftRun
import LinearMatroid.TwoRun

open LinearMatroid LinearMatroid.Two LinearMatroid.TwoRun

-- Reject one minimum on the left, meld with the right, take both ends.
def exampleTree : Tree :=
  .batch (.join (.batch .nil [0,1] 1 0) (.batch .nil [2,3] 0 0)) [4] 1 1

def program := build exampleTree

def demo (weights : List Nat) :=
  run (ids exampleTree) program (fun i => weights[i]?.getD 0)

#eval (Decision.depth program.low, Decision.depth program.high)
#eval demo [9,1,7,3,8]
#eval demo [1,1,1,1,1]
#check correct exampleTree (by decide)

-- The program sees only pairwise answers. Here every key is negative.
def signedKeys (x : Nat) : Int := [-1,-9,-3,-7,-2][x]?.getD 0
def oracle : Comparison.Oracle := fun x y => decide (signedKeys x ≤ signedKeys y)
#eval query (ids exampleTree) program oracle

-- Label 7 is disclosed early. Marking the whole first group would be wrong.
namespace Early
open LinearMatroid.SoftOrder
def arrivals := [0,1,2,3,4,5,6,7]
def reports := [[7,0],[1],[2],[3],[4],[5],[6],[]]
def rejected (x : Nat) := decide (x = 0)

theorem legal : Drain arrivals reports id 1 := by
  have h : ∀ i ∈ List.range 9, arrivals.take i ⊆ (reports.take i).flatten ∧
      (reports.take i).flatten.length ≤ i + 1 := by decide
  refine ⟨rfl,by decide,by decide,⟨arrivals,.refl _,by decide,?_⟩,?_⟩
  · exact fun i hi => (h i (List.mem_range.mpr (Nat.lt_succ_of_le hi))).1
  · exact fun i hi => (h i (List.mem_range.mpr (Nat.lt_succ_of_le hi))).2

def reps := sample arrivals reports id
#eval reps
#eval certify arrivals reps.1 id rejected
#check certificates (by decide) legal rejected
end Early

-- At most one of 0,1 and at most two overall. Reuse the same tree.
namespace Quotas
def xs := [0,1,2,3]
def rules : List Family.Rule := [⟨fun i => decide (i < 2),1⟩,⟨fun _ => true,2⟩]
def tree := FamilyRun.compile xs rules
def select (le : Comparison.Oracle) :=
  let p := Comparison.run le tree
  (p.1,xs.filter p.2)

#eval select oracle
#eval select (fun _ _ => true)
#eval select (fun i j => decide (i ≥ j))
#eval Decision.depth (FamilyRun.compile [] [])
end Quotas
