import LinearMatroid.Cover

/-! Ordered pair transfer under greedy disagreement. -/
namespace LinearMatroid.PivotCube
open Classical
noncomputable section
variable {ι : Type}

def rises (M : Rank ι) (S : Mask ι) (x : ι) := M.r S < M.r (add x S)

/-- The displaced y is an exact substitute for x over the old prefix. -/
theorem pivot (M : Rank ι) (S : Mask ι) (x y : ι)
    (before : rises M S y) (after : ¬ rises M (add x S) y) :
    rises M S x ∧ ¬ rises M (add y S) x := by
  have e : add y (add x S) = add x (add y S) := by
    funext z; simp [add,or_left_comm]
  unfold rises at *
  rw [e] at after
  have := M.step x S
  have := M.step x (add y S)
  omega

/-- The same prefix flat results whichever member of a pair is used.
The invariant holds with any extra test set W. -/
def Same (M : Rank ι) (S T : Mask ι) :=
  ∀ W : Mask ι, M.r (fun z => S z ∨ W z) = M.r (fun z => T z ∨ W z)

theorem replace (M : Rank ι) (S T : Mask ι) (x y : ι)
    (prev : Same M S T) (before : rises M S y) (after : ¬ rises M (add x S) y) :
    Same M (add y S) (add x T) := by
  intro W
  have h := (pivot M S x y before after).2
  unfold rises at h after
  have a := M.diminish y (add x S) (fun z => add x S z ∨ W z) (fun _ => Or.inl)
  have b := M.diminish x (add y S) (fun z => add y S z ∨ W z) (fun _ => Or.inl)
  have c := (M.step y (fun z => add x S z ∨ W z)).1
  have d := (M.step x (fun z => add y S z ∨ W z)).1
  have e : add y (fun z => add x S z ∨ W z) = add x (fun z => add y S z ∨ W z) := by
    funext z; simp [add,or_assoc,or_left_comm]
  have f : M.r (fun z => add x S z ∨ W z) = M.r (fun z => add x T z ∨ W z) := by
    simpa [add,or_assoc,or_left_comm] using prev (add x W)
  rw [e] at a c
  omega

/-- Select the more expensive orientation of each pair. The four
bits record whether each element wins first and second in the pair. -/
def miss (first second : Bool) : Nat :=
  (if first then 0 else 1) + (if second then 1 else 0)

structure Slice where
  x : Bool
  xy : Bool
  y : Bool
  yx : Bool

def bad (s : Slice) : Nat :=
  if s.x && !s.yx && s.y && !s.xy then 0 else 1

def charge (s : Slice) (flip : Bool) : Nat :=
  if flip then miss s.y s.xy else miss s.x s.yx

def costly (s : Slice) := decide (charge s false < charge s true)

theorem localBill (s : Slice) : bad s ≤ charge s (costly s) := by
  obtain ⟨a,b,c,d⟩ := s
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem transfer (ss : List Slice) (D : Nat)
    (budget : ∀ f : Slice → Bool, (ss.map (fun s => charge s (f s))).sum ≤ D) :
    (ss.map bad).sum ≤ D := by
  apply Nat.le_trans _ (budget costly)
  clear budget
  induction ss with
  | nil => exact Nat.le_refl _
  | cons s t ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (localBill s) ih

/-- Either order gives the correct marginal pattern at a good slice.
In particular the rank does not distinguish the two first elements
under any additional contractions. -/
theorem flat (M : Rank ι) (S : Mask ι) (x y : ι)
    (good : bad ⟨decide (rises M S x), decide (rises M (add y S) x),
      decide (rises M S y), decide (rises M (add x S) y)⟩ = 0) :
    Same M (add y S) (add x S) := by
  simp [bad] at good
  exact replace M S S x y (fun _ => rfl) good.2.2.1 good.2.1

/-- Contract any extra retained basis labels. As long as y still
wins, the same switch survives. -/
theorem retain (M : Rank ι) (S T : Mask ι) (x y : ι) (sub : Sub S T)
    (after : ¬ rises M (add x S) y) (win : rises M T y) :
    rises M T x ∧ ¬ rises M (add y T) x := by
  exact pivot M T x y win (fun h => after (Rank.smaller
    (fun z hz => hz.imp_right (sub z)) h))

/-- A direct sum across a cut cannot separate a surviving pair.
These four equations express additivity with x left and y right. -/
theorem connected (M : Rank ι) (S : Mask ι) (x y : ι)
    (win : rises M S y) (lose : ¬ rises M (add x S) y)
    (a b c d : Nat) (empty : M.r S = a+b) (one : M.r (add x S) = c+b)
    (other : M.r (add y S) = a+d) (both : M.r (add y (add x S)) = c+d) :
    False := by
  unfold rises at *
  omega

end
end LinearMatroid.PivotCube
