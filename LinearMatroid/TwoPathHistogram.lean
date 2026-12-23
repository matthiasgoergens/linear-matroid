import LinearMatroid.TwoPathGroups

namespace LinearMatroid.Two.PathProof
open Offline TwoEndpoints

abbrev Paint := Nat → Shade

def bucket (xs : IDs) (p : Paint) (a : Shade) := xs.filter (fun x => decide (p x = a))

theorem partition (xs : IDs) (p : Paint) :
    let b := bucket xs p
    (b .rr ++ b .aa ++ b .ra ++ b .rl ++ b .la ++ b .ll).Perm xs := by
  dsimp only
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    have h := ih.cons x
    apply List.Perm.trans _ h
    have lift {a b d : IDs} (z : b.Perm (x::d)) : (a++b).Perm (x::(a++d)) :=
      (z.append_left a).trans List.perm_middle
    cases e : p x <;> simp [bucket,e,List.append_assoc]
    all_goals repeat apply lift
    all_goals exact .refl _

def region (xs : IDs) (p : Paint) (cs : List Shade) :=
  xs.filter (fun x => decide (p x ∈ cs))

theorem piece (xs : IDs) (p : Paint) (a : Shade) :
    region xs p [a] = bucket xs p a := by simp [region,bucket]

theorem three (xs : IDs) (p : Paint) (a b d : Shade) (f : Test)
    (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) :
    (region xs p [a,b,d]).countP f = (bucket xs p a).countP f +
      (bucket xs p b).countP f + (bucket xs p d).countP f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [region,bucket,List.countP_filter,List.countP_cons,Bool.and_eq_true,
      decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false] at ih ⊢
    by_cases c : p x = a
    · simp [c,ab,ad] at *; split <;> omega
    by_cases d' : p x = b
    · simp [d',bd,Ne.symm ab] at *; split <;> omega
    simp [c,d'] at *; split <;> omega

theorem histogram (u : Path) (s q : Nat) (w : Weight) (inj : injective w)
    (nd : (labels u).Nodup) (p : Paint) (cs : List Shade) (F : Counts → Nat)
    (inc : ∀ x ∈ labels u, F (after u s q w x) =
        F (before u s q w x) + (if p x ∈ cs then 1 else 0)) (t : Nat) :
    F (c u s q (cheap w t)) = F (c u s q (cheap w 0)) +
      (region (labels u) p cs).countP (cheap w t) := by
  induction t with
  | zero =>
    have z : (region (labels u) p cs).countP (cheap w 0) = 0 :=
      List.countP_eq_zero.mpr (by simp [cheap])
    rw [z,Nat.add_zero]
  | succ t ih =>
    by_cases ex : ∃ x ∈ labels u, w x = t
    · obtain ⟨x,hx,rfl⟩ := ex
      rw [count_jump (region (labels u) p cs) (nd.filter _) w inj x]
      have mem : x ∈ region (labels u) p cs ↔ p x ∈ cs := by simp [region,hx]
      simp only [mem,←Nat.add_assoc,←ih]
      exact inc x hx
    · have e (x : Nat) (hx : x ∈ labels u) : cheap w (t+1) x = cheap w t x := by
        have ne : w x ≠ t := fun h => ex ⟨x,hx,h⟩
        simp [cheap]; omega
      have a := c_agree s q _ _ _ e
      have b : (region (labels u) p cs).countP (cheap w (t+1)) =
          (region (labels u) p cs).countP (cheap w t) :=
        List.countP_congr (fun x hx => by rw [e x (List.mem_filter.mp hx).1])
      rwa [a,b]


theorem two (xs : IDs) (p : Paint) (a b : Shade) (f : Test) (ab : a ≠ b) :
    (region xs p [a,b]).countP f = (bucket xs p a).countP f + (bucket xs p b).countP f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [region,bucket,List.countP_filter,List.countP_cons,Bool.and_eq_true,
      decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false] at ih ⊢
    by_cases e : p x = a
    · simp [e,ab] at *; split <;> omega
    simp [e] at *; split <;> omega

def Painted (u : Path) (s : Nat) (w : Weight) (p : Paint) :=
  ∀ x, classes u s w x (p x)

structure SummaryEq (u : Path) (s : Nat) (w : Weight) (p : Paint) (t : Nat) : Prop where
  hiR : (c u s 0 (cheap w t)).rejected =
    (c u s 0 (cheap w 0)).rejected + (region (labels u) p [.rr,.rl,.ra]).countP (cheap w t)
  hiH : (c u s 0 (cheap w t)).live =
    (c u s 0 (cheap w 0)).live + (region (labels u) p [.ll,.la]).countP (cheap w t)
  hiA : (c u s 0 (cheap w t)).accepted =
    (c u s 0 (cheap w 0)).accepted + (region (labels u) p [.aa]).countP (cheap w t)
  loR : (c u s s (cheap w t)).rejected =
    (c u s s (cheap w 0)).rejected + (region (labels u) p [.rr]).countP (cheap w t)
  loH : (c u s s (cheap w t)).live =
    (c u s s (cheap w 0)).live + (region (labels u) p [.ll,.rl]).countP (cheap w t)
  loA : (c u s s (cheap w t)).accepted =
    (c u s s (cheap w 0)).accepted + (region (labels u) p [.aa,.la,.ra]).countP (cheap w t)

private theorem histR (u : Path) (s q : Nat) (w : Weight) (inj : injective w)
    (nd : (labels u).Nodup) (p : Paint) (cs : List Shade)
    (h : ∀ x, R u s q w x ↔ p x ∈ cs) (t : Nat) :
    (c u s q (cheap w t)).rejected = (c u s q (cheap w 0)).rejected +
      (region (labels u) p cs).countP (cheap w t) := by
  apply histogram u s q w inj nd p cs Counts.rejected _ t
  intro x hx
  obtain ⟨r,l,a,e⟩ := jump u s q w x inj nd
  simp only [hx,ite_true] at e
  unfold total at e
  simp only [← h,R]
  split <;> omega

private theorem histH (u : Path) (s q : Nat) (w : Weight) (inj : injective w)
    (nd : (labels u).Nodup) (p : Paint) (cs : List Shade)
    (h : ∀ x, L u s q w x ↔ p x ∈ cs) (t : Nat) :
    (c u s q (cheap w t)).live = (c u s q (cheap w 0)).live +
      (region (labels u) p cs).countP (cheap w t) := by
  apply histogram u s q w inj nd p cs Counts.live _ t
  intro x hx
  obtain ⟨r,l,a,e⟩ := jump u s q w x inj nd
  simp only [hx,ite_true] at e
  unfold total at e
  split <;> rename_i d
  · have := (h x).mpr d
    unfold L R A at this; omega
  · have := mt (h x).mp d
    unfold L R A at this; omega

private theorem histA (u : Path) (s q : Nat) (w : Weight) (inj : injective w)
    (nd : (labels u).Nodup) (p : Paint) (cs : List Shade)
    (h : ∀ x, A u s q w x ↔ p x ∈ cs) (t : Nat) :
    (c u s q (cheap w t)).accepted = (c u s q (cheap w 0)).accepted +
      (region (labels u) p cs).countP (cheap w t) := by
  apply histogram u s q w inj nd p cs Counts.accepted _ t
  intro x hx
  obtain ⟨r,l,a,e⟩ := jump u s q w x inj nd
  simp only [hx,ite_true] at e
  unfold total at e
  simp only [← h,A]
  split <;> omega

set_option maxHeartbeats 800000 in
theorem counts (u : Path) (s : Nat) (w : Weight) (inj : injective w)
    (nd : (labels u).Nodup) (p : Paint) (ok : Painted u s w p) (t : Nat) :
    SummaryEq u s w p t := by
  refine ⟨histR _ _ _ _ inj nd _ _ ?_ t,histH _ _ _ _ inj nd _ _ ?_ t,
    histA _ _ _ _ inj nd _ _ ?_ t,histR _ _ _ _ inj nd _ _ ?_ t,
    histH _ _ _ _ inj nd _ _ ?_ t,histA _ _ _ _ inj nd _ _ ?_ t⟩
  all_goals
    intro x
    have hi := exclusive u s 0 w x inj nd
    have lo := exclusive u s s w x inj nd
    have h := ok x
    cases e : p x <;> rw [e] at h <;> simp [classes,L] at h ⊢ <;> grind

end LinearMatroid.Two.PathProof
