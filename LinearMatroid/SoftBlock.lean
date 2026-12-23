import LinearMatroid.TwoLocal
import LinearMatroid.SoftOrder

/-! Group consecutive first reports by fours, using the minimum of
each group. A prefix ending inside a group pays at most three extra
positions. No global ordering within the prefix is assumed. -/
namespace LinearMatroid.SoftOrder
open Offline

structure Good (xs reps : IDs) (w : Weight) (e : Nat) : Prop where
  sub : reps.Sublist xs
  high : 4*reps.length ≤ xs.length+3
  low : xs.length ≤ 4*reps.length
  scale : ∀ t, xs.countP (cheap w t) ≤ 4*reps.countP (cheap w t)
  upper : ∀ t, 4*reps.countP (cheap w t) ≤ xs.countP (cheap w t)+e+3

private structure Pack (ys reps : IDs) (w : Weight) : Prop where
  sub : reps.Sublist ys
  high : 4*reps.length ≤ ys.length+3
  low : ys.length ≤ 4*reps.length
  scale : ∀ t, ys.countP (cheap w t) ≤ 4*reps.countP (cheap w t)
  prefixBound : ∀ t n, (ys.drop n).countP (cheap w t) = 0 →
    4*reps.countP (cheap w t) ≤ n+3

private theorem Pack.step {ys reps : IDs} {w : Weight} {x : Nat}
    (h : Pack (ys.drop 4) reps w) (hx : x ∈ ys.take 4)
    (lo : ∀ y ∈ ys.take 4, w x ≤ w y) : Pack ys (x::reps) w := by
  have le := List.length_pos_of_mem hx
  have a := h.high
  have b := h.low
  rw [List.length_drop] at a b
  rw [List.length_take] at le
  have sub : (x::reps).Sublist ys := by
    have d := (List.singleton_sublist.mpr hx).append h.sub
    rw [List.take_append_drop] at d
    exact d
  refine ⟨sub,?_,?_,?_,?_⟩
  · rw [List.length_cons]
    by_cases large : 4 ≤ ys.length
    · omega
    · have e := h.sub.length_le
      rw [List.length_drop] at e
      omega
  · rw [List.length_cons]; omega
  · intro t
    have split := List.countP_append (p:=cheap w t) (l₁:=ys.take 4) (l₂:=ys.drop 4)
    rw [List.take_append_drop] at split
    have d := h.scale t
    rw [List.countP_cons]
    split
    · have c := List.countP_le_length (l:=ys.take 4) (p:=cheap w t)
      rw [List.length_take] at c
      omega
    next notCheap =>
      have c : (ys.take 4).countP (cheap w t) = 0 := by
        apply List.countP_eq_zero.mpr
        intro y hy
        have := lo y hy
        simp [cheap] at notCheap ⊢; omega
      omega
  · intro t n after
    by_cases z : n = 0
    · subst n
      rw [List.drop_zero] at after
      have e := sub.countP_le (p:=cheap w t)
      omega
    have drop : (ys.drop 4).drop (n-4) = (ys.drop n).drop (4-n) := by
      rw [List.drop_drop,List.drop_drop,show 4+(n-4) = n+(4-n) by omega]
    have e : ((ys.drop 4).drop (n-4)).countP (cheap w t) = 0 := by
      rw [drop]
      exact Nat.eq_zero_of_le_zero (Nat.le_trans (List.drop_sublist (4-n) (ys.drop n)).countP_le (Nat.le_of_eq after))
    have d := h.prefixBound t (n-4) e
    rw [List.countP_cons]
    split <;> omega

private theorem pack (ys : IDs) (K : Worlds) (safe : ∀ w, K w → injective w) :
    Can K (fun J => ∃ reps, ∀ w, J w → Pack ys reps w) (4*ys.length) := by
  induction ys using WellFounded.induction (measure List.length).wf generalizing K with
  | _ ys ih =>
    by_cases z : ys = []
    · subst ys
      exact .leaf ⟨[],fun _ _ => by constructor <;> simp⟩
    have yz := List.length_pos_iff.mpr z
    have len : (ys.take 4).length ≤ 4 := by rw [List.length_take]; omega
    have ne : (ys.take 4).length > 0 := by rw [List.length_take]; omega
    have smaller : (ys.drop 4).length < ys.length := by rw [List.length_drop]; omega
    have pay : 2*(ys.take 4).length + 4*(ys.drop 4).length ≤ 4*ys.length := by
      simp only [List.length_take,List.length_drop]; omega
    apply Can.mono _ pay
    apply (Two.queryBound 2 K (ys.take 4) safe len).bind
    intro J sub known
    by_cases ex : ∃ w, J w
    · obtain ⟨w,hw⟩ := ex
      obtain ⟨u,p,o⟩ := Two.arrange hw known
      cases u with
      | nil => have := p.length_eq; rw [List.length_nil] at this; omega
      | cons x xs =>
        apply (ih (ys.drop 4) smaller J (fun v hv => safe v (sub v hv))).bind (m:=0)
        intro L sub' g
        obtain ⟨reps,r⟩ := g
        refine .leaf ⟨x :: reps,fun v hv =>
          Pack.step (r v hv) (p.subset (by simp)) (fun y hy => ?_)⟩
        rcases List.mem_cons.mp (p.symm.subset hy) with rfl|hy'
        · exact Nat.le_refl _
        · exact (List.pairwise_cons.mp (o v (sub' _ hv))).1 y hy'
    · exact .leaf ⟨[],fun v hv => (ex ⟨v,hv⟩).elim⟩

private theorem Pack.good {xs ys reps : IDs} {w : Weight} {e : Nat}
    (h : Pack ys reps w) (nd : xs.Nodup) (c : Covers xs ys w e) :
    Good xs (xs.filter (fun x => decide (x ∈ reps))) w e := by
  have p := c.1
  have dy := p.nodup_iff.mpr nd
  have perm : (xs.filter (fun x => decide (x ∈ reps))).Perm reps := by
    rw [List.perm_ext_iff_of_nodup (nd.filter _) (h.sub.nodup dy)]
    intro x
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun q => q.2,fun hx => ⟨p.subset (h.sub.subset hx),hx⟩⟩
  refine ⟨List.filter_sublist,?_,?_,?_,?_⟩
  · rw [perm.length_eq,←p.length_eq]; exact h.high
  · rw [perm.length_eq,←p.length_eq]; exact h.low
  · intro t; rw [perm.countP_eq,←p.countP_eq]; exact h.scale t
  · intro t
    rw [perm.countP_eq]
    let n := xs.countP (cheap w t) + e
    apply h.prefixBound t n
    apply List.countP_eq_zero.mpr
    intro x hx cheapx
    have h₁ := c.2 t x (p.subset ((List.drop_sublist _ _).subset hx)) (of_decide_eq_true cheapx)
    have disjoint := (List.nodup_append.mp
        (show (ys.take n ++ ys.drop n).Nodup by rw [List.take_append_drop]; exact dy)).2.2
    exact disjoint x h₁ x hx rfl

/-- Only the soft cover is supplied. All subsequent comparisons are
within groups of four, including the possibly incomplete final group. -/
theorem group {xs ys : IDs} {K : Worlds} {e : Nat} (nd : xs.Nodup)
    (safe : ∀ w, K w → injective w) (h : ∀ w, K w → Covers xs ys w e) :
    Can K (fun J => ∃ reps, ∀ w, J w → Good xs reps w e) (4*xs.length) := by
  by_cases ex : ∃ w, K w
  · obtain ⟨w,hw⟩ := ex
    rw [← (h w hw).1.length_eq]
    apply (pack ys K safe).bind (m:=0)
    intro J sub p
    obtain ⟨reps,r⟩ := p
    exact .leaf ⟨_,fun v hv => (r v hv).good nd (h v (sub v hv))⟩
  · exact .leaf ⟨[],fun v hv => (ex ⟨v,hv⟩).elim⟩

end LinearMatroid.SoftOrder
