import Std

namespace LinearMatroid.ClusterTest

/-- Process largest balls first. The input list is in increasing order. -/
theorem packing {α : Type} (hit : α → α → Prop) (r : α → Nat)
    (self : ∀ x, hit x x) (xs : List α)
    (sorted : xs.Pairwise fun x y => r x ≤ r y) :
    ∃ ys : List α, ys ⊆ xs ∧ ys.Pairwise (fun x y => ¬hit x y) ∧
      ∀ x ∈ xs, ∃ y ∈ ys, r x ≤ r y ∧ hit x y := by
  classical
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp sorted
    obtain ⟨ys, sub, sep, cover⟩ := ih rest
    by_cases h : ∃ y ∈ ys, hit x y
    · obtain ⟨y, mem, xy⟩ := h
      refine ⟨ys, fun _ m => List.mem_cons_of_mem _ (sub m), sep, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨y, mem, first y (sub mem), xy⟩
      · exact cover z hz
    · refine ⟨x :: ys, List.cons_subset_cons x sub, List.pairwise_cons.mpr
        ⟨fun y m xy => h ⟨y,m,xy⟩, sep⟩, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨z, by simp, Nat.le_refl _, self z⟩
      · obtain ⟨y,m,le,zy⟩ := cover z hz
        exact ⟨y,List.mem_cons_of_mem _ m,le,zy⟩

/-- Two laws on one finite test tree. w is credit plus six, h is a
risk allowance, steps is the mean under the prior and risk is the
probability of abstention on a fixed good input. -/
inductive Test : Rat → Rat → Rat → Rat → Prop
  | fail {w h} (low : 0 ≤ w) (covers : 1 ≤ h) : Test w h 0 1
  | submit {w h} (low : 0 ≤ w) (pos : 0 ≤ h) : Test w h 0 0
  | ask {w h l r u v p q : Rat} (live : 7 ≤ w) (pos : 0 ≤ h)
      (p0 : 1/6 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1/10)
      (yes : Test (w+1) (31/32*h) l u)
      (no : Test (w-7) (5/4*h) r v) :
      Test w h (1+(1-p)*l+p*r) ((1-q)*u+q*v)

theorem control {w h steps risk} (t : Test w h steps risk) :
    steps ≤ 3*w ∧ risk ≤ h := by
  induction t with
  | fail => grind
  | submit => grind
  | @ask w h l r u v p q live pos p0 p1 q0 q1 yes no ih jh =>
    have a := Rat.mul_le_mul_of_nonneg_left ih.1 (show 0 ≤ 1-p by grind)
    have b := Rat.mul_le_mul_of_nonneg_left jh.1 (show 0 ≤ p by grind)
    have c := Rat.mul_le_mul_of_nonneg_left ih.2 (show 0 ≤ 1-q by grind)
    have d := Rat.mul_le_mul_of_nonneg_left jh.2 q0
    have e := Rat.mul_le_mul_of_nonneg_left q1 pos
    grind

theorem start {steps risk} (t : Test 38 ((31/32)^32) steps risk) :
    steps ≤ 114 ∧ risk < 1/2 := by
  have := control t
  have : (31/32 : Rat)^32 < 1/2 := by decide +kernel
  grind

theorem loss : (32/31 : Rat)^7 ≤ 5/4 := by decide +kernel

end LinearMatroid.ClusterTest
