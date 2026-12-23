import LinearMatroid.TwoPathHistogram

namespace LinearMatroid.Two.PathProof
open Offline TwoEndpoints

def info (b : Shade → IDs) (f g : Nat) (h : Test) : Summary :=
  ⟨f,g,(b .rl).length,(b .la).length,(b .ra).length,(b .ll).length,
   (b .rl).countP h,(b .la).countP h,(b .ra).countP h,(b .ll).countP h,
   (b .rr).countP h,(b .aa).countP h⟩

theorem boundary (u : Path) (s : Nat) (w : Weight) :
    total (c u s 0 (cheap w 0)) = 0 ∧ total (c u s s (cheap w 0)) = s := by
  induction u using snoc with
  | base => simp [c,pathEval,total]
  | more u xs k j ih =>
    have z : xs.countP (cheap w 0) = 0 := List.countP_eq_zero.mpr (by simp [cheap])
    simp only [c_step,z,total,act] at *
    omega

theorem full_live (u : Path) (s : Nat) (w : Weight) (t : Nat)
    (h : ∀ x ∈ labels u, w x < t) :
    (c u s s (cheap w t)).live = (c u s s (cheap w t)).size := by
  induction u using snoc with
  | base => rfl
  | more u xs k j ih =>
    rw [labels_step,List.forall_mem_append] at h
    have eq : xs.countP (cheap w t) = xs.length :=
      List.countP_eq_length.mpr (by simpa [cheap] using h.2)
    rw [c_step]
    simp only [act,eq,ih h.1]
    omega

theorem top_key (xs : IDs) (w : Weight) : ∃ t, ∀ x ∈ xs, w x < t := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨t,h⟩ := ih
    refine ⟨max (w x+1) t,fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl|hy
    · omega
    · have := h y hy; omega

structure Ends (u : Path) (s : Nat) (w : Weight) (p : Paint) (f g : Nat) : Prop where
  roomX : f + g + (bucket (labels u) p .ra).length + (bucket (labels u) p .rl).length ≤ s
  roomY : f + g + (bucket (labels u) p .ra).length + (bucket (labels u) p .la).length ≤ s
  r : (c u s s (cheap w 0)).rejected =
      f + (bucket (labels u) p .rl).length + (bucket (labels u) p .ra).length
  a : (c u s s (cheap w 0)).accepted = g
  size : (c u s s (cheap w 0)).size =
      s - (f + g + (bucket (labels u) p .ra).length) + (bucket (labels u) p .ll).length

theorem rooms (u : Path) (s : Nat) (w : Weight) (inj : injective w)
    (nd : (labels u).Nodup) (p : Paint) (ok : Painted u s w p) : ∃ f g, Ends u s w p f g := by
  obtain ⟨t,hw⟩ := top_key (labels u) w
  obtain ⟨hr,hh,_,lr,lh,_⟩ := counts u s w inj nd p ok t
  have z (b : Shade) : (bucket (labels u) p b).countP (cheap w t) =
      (bucket (labels u) p b).length :=
    List.countP_eq_length.mpr (fun x hx => decide_eq_true (hw x (List.mem_filter.mp hx).1))
  rw [three _ _ _ _ _ _ (by decide) (by decide) (by decide),z,z,z] at hr
  rw [two _ _ _ _ _ (by decide),z,z] at hh lh
  rw [piece,z] at lr
  have ⟨m,n⟩ := c_mono (Nat.zero_le s) s (cheap w t) u
  have e := full_live u s w t hw
  have h := c_size u s s s (cheap w t) (cheap w 0)
  have b := boundary u s w
  unfold total at b
  refine ⟨(c u s s (cheap w 0)).rejected - ((bucket (labels u) p .rl).length +
    (bucket (labels u) p .ra).length),(c u s s (cheap w 0)).accepted,?_⟩
  constructor <;> omega

theorem fine (u : Path) (s : Nat) (w : Weight) (inj : injective w)
    (nd : (labels u).Nodup) (p : Paint) (ok : Painted u s w p) (t f g : Nat)
    (e : Ends u s w p f g) : Fits s (info (bucket (labels u) p) f g (cheap w t)) := by
  refine ⟨e.roomX,e.roomY,List.countP_le_length,List.countP_le_length,
    List.countP_le_length,List.countP_le_length,?_⟩
  simp only [info]
  by_cases h : (bucket (labels u) p .la).countP (cheap w t) = 0
  · exact .inl h
  right
  obtain ⟨y,hy,cy⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero h)
  have my : p y = .la := of_decide_eq_true (List.mem_filter.mp hy).2
  apply List.countP_eq_length.mpr
  intro x hx
  have mx : p x = .rl := of_decide_eq_true (List.mem_filter.mp hx).2
  have a := ok x
  have b := ok y
  rw [mx,classes] at a
  rw [my,classes] at b
  exact decide_eq_true (Nat.lt_trans (separated u s w x y inj nd a.1 a.2 b.1 b.2)
    (of_decide_eq_true cy))

theorem data (u : Path) (s : Nat) (w : Weight) (inj : injective w)
    (nd : (labels u).Nodup) (p : Paint) (ok : Painted u s w p) (t f g : Nat)
    (e : Ends u s w p f g) :
    let d := info (bucket (labels u) p) f g (cheap w t)
    c u s 0 (cheap w t) = high s d ∧ c u s s (cheap w t) = low s d := by
  obtain ⟨hr,hh,ha,lr,lh,la⟩ := counts u s w inj nd p ok t
  rw [three _ _ _ _ _ _ (by decide) (by decide) (by decide)] at hr la
  rw [two _ _ _ _ _ (by decide)] at hh lh
  rw [piece] at lr ha
  have h₀ := c_size u s 0 s (cheap w t) (cheap w 0)
  have h₁ := c_size u s s s (cheap w t) (cheap w 0)
  have b := boundary u s w
  unfold total at b
  obtain ⟨_,_,_,_,_⟩ := e
  have fields (x y : Counts) (u : x.size = y.size) (v : x.rejected = y.rejected)
      (r : x.live = y.live) (a : x.accepted = y.accepted) : x = y := by
    cases x; cases y; simp_all only
  dsimp only [high,low,info]
  constructor <;> apply fields <;> dsimp only <;> omega

end LinearMatroid.Two.PathProof
