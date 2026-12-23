import LinearMatroid.TwoPathSummary

/-! Six bounded-size batches reproduce an arbitrary two-ended path,
including underflows, for every unknown incoming collection of known
size and every order consistent on the local labels. -/
namespace LinearMatroid.Two.PathProof
open Offline TwoEndpoints

def ops (u : Path) (h : Test) : List Op := u.flatMap fun b =>
  [.add b.1.length (b.1.countP h),.reject b.2.1,.accept b.2.2]

theorem bridge (u : Path) (s q : Nat) (h : Test) : c u s q h = run s q (ops u h) := by
  induction u using snoc with
  | base => rfl
  | more u xs k j ih =>
    rw [c_step,ih]
    simp [ops,run,step,act,Nat.min_comm]

def move (x : Counts) (r a : Nat) : Counts := ⟨x.size,r+x.rejected,x.live,a+x.accepted⟩

theorem shift (u : Path) (s q : Nat) (h : Test) (r a : Nat) :
    pathEval h u ⟨s,r,q,a⟩ = move (c u s q h) r a := by
  induction u using snoc with
  | base => simp [c,pathEval,move]
  | more u xs k j ih =>
    rw [c_step]
    simp only [pathEval,List.foldl_append,List.foldl_cons,List.foldl_nil] at ih ⊢
    rw [ih]
    simp [move,act,Nat.add_assoc]

def detach (b : Shade → IDs) : Tree :=
  .join (.batch .nil (b .rr) (b .rr).length 0)
    (.batch .nil (b .aa) 0 (b .aa).length)

def short (b : Shade → IDs) (f g : Nat) : Path :=
  [([],f,g),(b .ra,(b .ra).length,(b .ra).length),
   (b .rl ++ b .la,(b .rl).length,(b .la).length),(b .ll,0,0)]

theorem detached (b : Shade → IDs) (h : Test) :
    eval h (detach b) = ⟨0,(b .rr).countP h,0,(b .aa).countP h⟩ := by
  have e := List.countP_le_length (l:=b .rr) (p:=h)
  simp [eval,plus,act,detach,Nat.min_eq_right e,Nat.sub_eq_zero_of_le e]

theorem last (x : Counts) (n d : Nat) (e : d ≤ n) (ok : x.live ≤ x.size) :
    act x n d 0 0 = step x (.add n d) := by
  simp [act,step,Nat.min_eq_right (Nat.add_le_add ok e),
    Nat.sub_eq_zero_of_le (Nat.add_le_add ok e)]

theorem compress (b : Shade → IDs) (f g s q : Nat) (h : Test) :
    run s q (schedule (info b f g h)) =
      pathEval h (short b f g) (plus ⟨s,0,q,0⟩ (eval h (detach b))) := by
  rw [detached]
  simp only [plus,Nat.add_zero,Nat.zero_add,shift]
  let x := act (act (act ⟨s,0,q,0⟩ 0 0 f g)
    (b .ra).length ((b .ra).countP h) (b .ra).length (b .ra).length)
    ((b .rl ++ b .la).length) ((b .rl ++ b .la).countP h)
    (b .rl).length (b .la).length
  have ok : x.live ≤ x.size := Nat.min_le_left _ _
  change _ = move (act x (b .ll).length ((b .ll).countP h) 0 0) _ _
  rw [last _ _ _ List.countP_le_length ok]
  simp only [run,schedule,info,List.foldl_cons,List.foldl_nil,step,move,x,
    act,List.length_append,List.countP_append,Nat.add_zero,Nat.zero_add,Counts.mk.injEq]
  simp [Nat.min_comm,Nat.add_comm]

theorem response (u : Path) (s : Nat) (w : Weight) (inj : injective w)
    (nd : (labels u).Nodup) (p : Paint) (ok : Painted u s w p) (t f g : Nat)
    (e : Ends u s w p f g) (x : Counts) (size : x.size = s) (le : x.live ≤ s) :
    let b := bucket (labels u) p
    pathEval (cheap w t) u x =
      pathEval (cheap w t) (short b f g) (plus x (eval (cheap w t) (detach b))) := by
  rcases x with ⟨s',r,q,a⟩
  change s' = s at size
  subst s'
  change q ≤ s at le
  obtain ⟨hi,lo⟩ := data u s w inj nd p ok t f g e
  rw [bridge] at hi lo
  have rep := TwoEndpoints.replace le (fine u s w inj nd p ok t f g e) hi lo
  rw [compress] at rep
  dsimp only
  rw [shift,bridge,rep,detached]
  simp only [plus,Nat.add_zero,Nat.zero_add,shift,move,Nat.add_assoc]

private theorem translate (xs : IDs) (w v : Weight) (h : agrees w v xs) (t : Nat) :
    ∃ a, ∀ x ∈ xs, cheap v t x = cheap w a x := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨a,ha⟩ := ih (fun y hy z hz => h y (by simp [hy]) z (by simp [hz]))
    by_cases e : v x < t
    · refine ⟨max a (w x+1),?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · simp [cheap,e]; omega
      have d := h y (by simp [hy]) x (by simp)
      have z := Bool.eq_iff_iff.mp (ha y hy)
      apply Bool.eq_iff_iff.mpr
      simp only [cheap,decide_eq_true_eq] at z ⊢
      omega
    · refine ⟨min a (w x),?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · simp [cheap,e]; omega
      have d := h x (by simp) y (by simp [hy])
      have z := Bool.eq_iff_iff.mp (ha y hy)
      apply Bool.eq_iff_iff.mpr
      simp only [cheap,decide_eq_true_eq] at z ⊢
      omega

private theorem congruent (u : Path) (x : Counts) (f g : Test)
    (h : ∀ y ∈ labels u, f y = g y) : pathEval f u x = pathEval g u x := by
  cases x
  rw [shift,shift,c_agree _ _ _ _ _ h]

private theorem congruent_detach (b : Shade → IDs) (f g : Test)
    (h : ∀ y ∈ ids (detach b), f y = g y) : eval f (detach b) = eval g (detach b) := by
  simp only [detach,ids,List.nil_append,List.forall_mem_append] at h
  have a : (b .rr).countP f = (b .rr).countP g :=
    List.countP_congr fun y hy => by rw [h.1 y hy]
  have d : (b .aa).countP f = (b .aa).countP g :=
    List.countP_congr fun y hy => by rw [h.2 y hy]
  rw [detached,detached,a,d]

theorem summary (u : Path) (s : Nat) (w : Weight) (inj : injective w)
    (nd : (labels u).Nodup) (p : Paint) (ok : Painted u s w p) (f g : Nat)
    (e : Ends u s w p f g) :
    let b := bucket (labels u) p
    Summarizes u s w (detach b) (short b f g) := by
  let b := bucket (labels u) p
  have pe : (ids (detach b) ++ labels (short b f g)).Perm (labels u) := by
    simpa only [b,detach,ids,short,labels,List.flatMap_cons,List.flatMap_nil,
      List.nil_append,List.append_nil,List.append_assoc] using partition (labels u) p
  refine ⟨by rw [Two.size,detached],by simp [cost,short,detach],pe,?_⟩
  intro v hv t x sz le
  obtain ⟨a,ha⟩ := translate (labels u) w v hv t
  have h : ∀ y ∈ ids (detach b) ++ labels (short b f g), cheap v t y = cheap w a y :=
    fun y hy => ha y (pe.subset hy)
  rw [List.forall_mem_append] at h
  rw [congruent _ _ _ _ ha,congruent_detach b _ _ h.1,congruent _ _ _ _ h.2]
  exact response u s w inj nd p ok a f g e x sz le

end LinearMatroid.Two.PathProof

namespace LinearMatroid.Two
open Offline PathProof

theorem summarize (u : Path) (s : Nat) (w : Weight) (nd : (u.flatMap Prod.fst).Nodup)
    (inj : injective w) : ∃ p v, Summarizes u s w p v := by
  have ex : ∀ x, ∃ b, classes u s w x b := fun x => classify u s w x inj nd
  let p : Paint := fun x => Classical.choose (ex x)
  have ok : Painted u s w p := fun x => Classical.choose_spec (ex x)
  obtain ⟨f,g,h⟩ := rooms u s w inj nd p ok
  exact ⟨_,_,summary u s w inj nd p ok f g h⟩

end LinearMatroid.Two
