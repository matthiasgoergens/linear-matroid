import LinearMatroid.DagQuota

open LinearMatroid

-- Three departments. Each excludes one of the teams {0,1,2}, {3,4}, {5}.
-- Every person belongs to two departments. Each department can take two.
def people := [0,1,2,3,4,5]
def departments : List TwoFamily.Rule :=
  [⟨fun x => decide (3 ≤ x),0,2⟩,
   ⟨fun x => decide (x ≠ 3 ∧ x ≠ 4),0,2⟩,
   ⟨fun x => decide (x ≠ 5),0,2⟩]

def chosen := DagQuota.maximum people departments (fun x y => decide (x ≤ y))
#eval (chosen.calls,chosen.val)
#guard DagQuota.rank people departments == 3
#guard chosen.val.mergeSort == [2,4,5]
