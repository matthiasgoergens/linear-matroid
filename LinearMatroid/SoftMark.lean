import LinearMatroid.TwoCore

/-! After the sample solve, find the heaviest rejected representative
in this batch and mark everything at or below it. This takes at most
two comparisons per arrival, even if the representatives are unordered. -/
namespace LinearMatroid.SoftOrder
open Offline

def marks (xs reps : IDs) (w : Weight) (a : Test) :=
  xs.filter (fun x => (reps.filter a).any (fun y => decide (w x ≤ w y)))

private theorem greatest (x : Nat) (ys : IDs) (K : Worlds) :
    Can K (fun J => ∃ z ∈ x::ys, ∀ w, J w → ∀ i ∈ x::ys, w i ≤ w z) ys.length := by
  induction ys generalizing x K with
  | nil => exact .leaf ⟨x,by simp,by simp⟩
  | cons y ys ih =>
    rw [List.length_cons]
    apply Can.ask x y
    · apply (ih y _).bind (m:=0)
      intro J sub h
      obtain ⟨z,m,e⟩ := h
      exact .leaf ⟨z,.tail _ m,fun w hw => List.forall_mem_cons.mpr
        ⟨Nat.le_trans (sub w hw).2 (e w hw y (.head _)), e w hw⟩⟩
    · apply (ih x _).bind (m:=0)
      intro J sub h
      obtain ⟨z,m,e⟩ := h
      apply Can.leaf
      refine ⟨z,?_,fun w hw => ?_⟩
      · rw [List.mem_cons] at m
        exact List.mem_cons.mpr (m.imp_right fun u => .tail _ u)
      obtain ⟨l,r⟩ := List.forall_mem_cons.mp (e w hw)
      exact List.forall_mem_cons.mpr ⟨l,List.forall_mem_cons.mpr
        ⟨Nat.le_trans (Nat.le_of_not_ge (sub w hw).2) l,r⟩⟩

private theorem below (xs : IDs) (z : Nat) (K : Worlds) :
    Can K (fun J => ∃ zs : IDs, ∀ w, J w →
      xs.filter (fun x => decide (w x ≤ w z)) = zs) xs.length := by
  induction xs generalizing K with
  | nil => exact .leaf ⟨[],fun _ _ => rfl⟩
  | cons x xs ih =>
    rw [List.length_cons]
    apply Can.ask x z
    · apply (ih _).bind (m:=0)
      intro J sub h
      obtain ⟨zs,e⟩ := h
      exact .leaf ⟨x::zs,fun w hw => by
        rw [List.filter_cons_of_pos (p:=fun i => decide (w i ≤ w z)) (a:=x) (decide_eq_true (sub w hw).2),e w hw]⟩
    · apply (ih _).bind (m:=0)
      intro J sub h
      obtain ⟨zs,e⟩ := h
      exact .leaf ⟨zs,fun w hw => by
        rw [List.filter_cons_of_neg (by simp [(sub w hw).2]),e w hw]⟩

private theorem at_max {reps : IDs} {w : Weight} {a : Test} {z : Nat}
    (hz : z ∈ reps.filter a) (h : ∀ i ∈ reps.filter a, w i ≤ w z) (xs : IDs) :
    marks xs reps w a = xs.filter (fun x => decide (w x ≤ w z)) := by
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨y,hy,xy⟩ => Nat.le_trans xy (h y hy),fun le => ⟨z,hz,le⟩⟩

theorem scan (xs reps : IDs) (a : Test) (K : Worlds) (sub : reps.Sublist xs) :
    Can K (fun J => ∃ zs : IDs, ∀ w, J w → marks xs reps w a = zs) (2*xs.length) := by
  cases e : reps.filter a with
  | nil =>
    apply Can.leaf
    refine ⟨[],fun w _ => ?_⟩
    simp [marks,e]
  | cons y ys =>
    refine ((greatest y ys K).bind (m:=xs.length) (target:=fun J =>
      ∃ zs : IDs, ∀ w, J w → marks xs reps w a = zs) ?_).mono ?_
    · intro J _ m
      obtain ⟨z,hz,h⟩ := m
      apply (below xs z J).bind (m:=0)
      intro L sl r
      obtain ⟨zs,d⟩ := r
      rw [←e] at hz h
      exact .leaf ⟨zs,fun w hw => (at_max hz (h w (sl w hw)) xs).trans (d w hw)⟩
    · have le := (List.filter_sublist (p:=a)).trans sub |>.length_le
      rw [e,List.length_cons] at le
      omega

theorem many {xs reps : IDs} {w : Weight} {e : Nat}
    (upper : ∀ t, 4*reps.countP (cheap w t) ≤ xs.countP (cheap w t)+e+3) (a : Test) :
    4*reps.countP a ≤ (marks xs reps w a).length+e+3 := by
  rw [List.countP_eq_length_filter]
  by_cases em : reps.filter a = []
  · simp [em]
  have nonempty : (reps.filter a).map w ≠ [] := by simpa using em
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp (List.max_mem nonempty)
  have h (i : Nat) (hi : i ∈ reps.filter a) : w i ≤ w z := by
    rw [eq]
    exact List.le_max_of_mem (List.mem_map_of_mem hi)
  have f : (reps.filter a).countP (cheap w (w z+1)) = (reps.filter a).length :=
    List.countP_eq_length.mpr (fun i hi => decide_eq_true (Nat.lt_succ_of_le (h i hi)))
  have le := (List.filter_sublist (p:=a) (l:=reps)).countP_le (p:=cheap w (w z+1))
  rw [f] at le
  apply Nat.le_trans (Nat.mul_le_mul_left 4 le)
  rw [at_max hz h]
  have d : cheap w (w z+1) = (fun x => decide (w x ≤ w z)) := by funext x; simp [cheap]; omega
  have u := upper (w z+1)
  rw [List.countP_eq_length_filter (l:=xs),d] at u
  rw [d]
  exact u

end LinearMatroid.SoftOrder
