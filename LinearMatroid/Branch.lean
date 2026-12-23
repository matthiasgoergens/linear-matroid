import LinearMatroid.PlanTree

namespace LinearMatroid.Forest
open Offline Residual

private theorem counts (v : Weight) (t : Nat) (xs : IDs) :
    xs.countP (cheap v t) ≤ xs.countP (cheap v (t+1)) ∧
    (xs.countP (cheap v t) < xs.countP (cheap v (t+1)) ↔ ∃ x ∈ xs, v x = t) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ex : (∃ y ∈ x :: xs, v y = t) ↔ v x = t ∨ ∃ y ∈ xs, v y = t := by
      simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    rw [ex, ← ih.2, List.countP_cons,List.countP_cons]
    have := ih.1; clear ih ex
    by_cases a : v x < t
    · have b : v x < t+1 := by omega
      simp only [cheap,decide_eq_true_eq,a,b,ite_true]; omega
    by_cases b : v x < t+1 <;> simp only [cheap,decide_eq_true_eq,a,b,ite_true,ite_false] <;> omega

theorem monoEval (v : Weight) (s : Tree) (t u : Nat) (le : t ≤ u) :
    eval (cheap v t) s ≤ eval (cheap v u) s := by
  induction s with
  | nil => exact Nat.le_refl _
  | join a b ha hb => exact Nat.add_le_add ha hb
  | push a x ha =>
    simp only [eval, cheap, decide_eq_true_eq] at *
    split <;> split <;> omega
  | pop a ha => exact Nat.sub_le_sub_right ha _

theorem hasKey {v : Weight} (inj : injective v) (s : Tree) (x : Nat)
    (h : won v s x) : x ∈ ids s := by
  unfold won at h
  induction s with
  | nil => exact (Nat.lt_irrefl _ h).elim
  | join a b ha hb =>
    simp only [eval] at h
    rw [ids,List.mem_append]
    by_cases p : eval (cheap v (v x)) a < eval (cheap v (v x+1)) a
    · exact Or.inl (ha p)
    · exact Or.inr (hb (by omega))
  | push a y ha =>
    rw [ids,List.mem_cons]
    by_cases eq : v x = v y
    · exact Or.inl (inj _ _ eq)
    refine Or.inr (ha ?_)
    simp only [eval, cheap, decide_eq_true_eq] at *
    split at h <;> split at h <;> omega
  | pop a ha =>
    simp only [eval] at h
    exact ha (by omega)

theorem joinWin (v : Weight) (x : Nat) (s t : Tree) :
    won v (.join s t) x ↔ won v s x ∨ won v t x := by
  have := monoEval v s (v x) (v x+1) (by omega)
  have := monoEval v t (v x) (v x+1) (by omega)
  simp only [won, eval]
  omega

theorem extendWin {v : Weight} (inj : injective v)
    (s : Tree) (xs : IDs) (k x : Nat) :
    won v (extend s (batch xs k)) x ↔
      0 < eval (cheap v (v x+1)) (extend s (batch xs k)) ∧
      (won v s x ∨ x ∈ xs) := by
  have h := monoEval v s (v x) (v x+1) (by omega)
  have ⟨c,e⟩ := counts v (v x) xs
  have eq : (∃ z ∈ xs, v z = v x) ↔ x ∈ xs := by
    constructor
    · rintro ⟨z,hz,he⟩; rwa [← inj z x he]
    · exact fun hx => ⟨x,hx,rfl⟩
  rw [eq] at e
  simp only [won, eval_extend, run_batch]
  rw [← e]; omega

theorem extendIds (s : Tree) (xs : IDs) (k : Nat) :
    (ids (extend s (batch xs k))).Perm (ids s ++ xs) := by
  simpa only [keys_batch] using ids_extend s (batch xs k)

def Part (xs ys : IDs) := xs ⊆ ys ∧ (ys.Nodup → xs.Nodup)

theorem part_append {xs ys zs us : IDs} (h : Part xs ys) (g : Part zs us) :
    Part (xs ++ zs) (ys ++ us) := by
  constructor
  · intro x hx
    rw [List.mem_append] at hx ⊢
    exact hx.imp (fun i => h.1 i) (fun i => g.1 i)
  · rw [List.nodup_append, List.nodup_append]
    rintro ⟨hy,hu,he⟩
    exact ⟨h.2 hy,g.2 hu,fun x hx z hz => he x (h.1 hx) z (g.1 hz)⟩

theorem part_perm {xs ys zs us : IDs} (h : Part xs ys)
    (a : zs.Perm xs) (b : us.Perm ys) : Part zs us :=
  ⟨fun _ i => b.symm.subset (h.1 (a.subset i)), fun nd =>
    a.nodup_iff.mpr (h.2 (b.nodup_iff.mp nd))⟩

private theorem parts {l : Bool} {v : Weight} {p : PlanTree}
    (g : valid l v p) (a : Test) :
    Part (ids (samp l p)) (ids (orig p)) ∧ Part (marks a p) (ids (orig p)) := by
  induction p with
  | nil => exact ⟨⟨List.Subset.refl _,id⟩,⟨List.Subset.refl _,id⟩⟩
  | join s t hs ht =>
    rw [valid] at g
    exact ⟨part_append (hs g.1).1 (ht g.2).1, part_append (hs g.1).2 (ht g.2).2⟩
  | step s b ih =>
    rw [valid] at g
    have sub := g.2.sub
    have part := g.2.part a
    obtain ⟨r,m⟩ := ih g.1
    rw [samp,orig,marks]
    exact ⟨part_perm (part_append r ⟨sub.subset,sub.nodup⟩) (extendIds ..) (extendIds ..),
      part_perm (part_append m ⟨part.subset,part.nodup⟩) (.refl _) (extendIds ..)⟩

private theorem volume {l : Bool} {v : Weight} {p : PlanTree}
    (g : valid l v p) (a : Test) :
    (ids (orig p)).length ≤ 4*(ids (samp l p)).length + 3*cost p ∧
    4*(ids (samp l p)).length ≤ (ids (orig p)).length + 3*cost p ∧
    4*(ids (samp l p)).countP (hits l a) ≤ (marks a p).length + 6*cost p := by
  induction p with
  | nil => simp [orig,samp,marks,cost,ids]
  | join s t hs ht =>
    rw [valid] at g
    specialize hs g.1
    specialize ht g.2
    simp only [orig,samp,marks,ids,cost,List.length_append,List.countP_append]
    omega
  | step s b ih =>
    rw [valid] at g
    specialize ih g.1
    have := g.2.hi
    have := g.2.lo
    have := g.2.many a
    simp only [orig,samp,marks,cost,(extendIds ..).length_eq,
      (extendIds ..).countP_eq, List.length_append,List.countP_append]
    omega

theorem info {l : Bool} {v : Weight} {p : PlanTree} (g : valid l v p)
    (nd : (ids (orig p)).Nodup) (a : Test) :
    (ids (samp l p)).Nodup ∧ 4*(ids (samp l p)).length ≤ (ids (orig p)).length + 3*cost p ∧
    (marks a p).Nodup ∧ marks a p ⊆ ids (orig p) :=
  ⟨(parts g a).1.2 nd,(volume g a).2.1,(parts g a).2.2 nd,(parts g a).2.1⟩

private theorem spacing {l : Bool} {v : Weight} {p : PlanTree}
    (g : valid l v p) :
    eval (fun _ => true) (orig p) ≤ 4*eval (fun _ => true) (samp l p) + 6*cost p ∧
    4*eval (fun _ => true) (samp l p) ≤ eval (fun _ => true) (orig p) + 6*cost p := by
  induction p with
  | nil => simp [orig,samp,cost,eval]
  | join s t hs ht =>
    rw [valid] at g
    specialize hs g.1
    specialize ht g.2
    simp only [orig,samp,eval,cost]
    omega
  | step s b ih =>
    rw [valid] at g
    specialize ih g.1
    have := g.2.hi
    have := g.2.lo
    have hk : b.k ≤ 4*rounded l b.k + 3 ∧ 4*rounded l b.k ≤ b.k+3 := by
      unfold rounded
      split <;> omega
    simp only [orig,samp,cost,eval_extend,run_batch,List.countP_true]
    omega

private theorem count_hits (l : Bool) (a : Test) (xs : IDs) :
    if l then xs.countP (hits l a) + xs.countP a = xs.length
    else xs.countP (hits l a) = xs.countP a := by
  cases l <;> induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : a x <;> simp [hits,h] at * <;> omega

theorem progress {l : Bool} {v : Weight} {p : PlanTree} {a : Test}
    (g : valid l v p) (few : 96*cost p ≤ (ids (orig p)).length)
    (orient : if l then 2*eval (fun _ => true) (orig p) ≤ (ids (orig p)).length
              else (ids (orig p)).length ≤ 2*eval (fun _ => true) (orig p))
    (rank : (ids (samp l p)).countP a = eval (fun _ => true) (samp l p)) :
    16*(ids (samp l p)).length + (ids (orig p)).length ≤ 16*(marks a p).length := by
  have := spacing g
  have := volume g a
  have h := count_hits l a (ids (samp l p))
  cases l <;> simp only [Bool.false_eq_true, ite_false, ite_true] at orient h <;> omega

private theorem scale {l : Bool} {v : Weight} {p : PlanTree}
    (g : valid l v p) (t : Nat) :
    if l then eval (cheap v t) (orig p) ≤ 4*eval (cheap v t) (samp l p)
    else 4*eval (cheap v t) (samp l p) ≤ eval (cheap v t) (orig p) := by
  induction p with
  | nil => simp [orig,samp,eval]
  | join a b ha hb =>
    rw [valid] at g
    specialize ha g.1
    specialize hb g.2
    simp only [orig,samp,eval]
    cases l <;> simp at ha hb ⊢ <;> omega
  | step a b ih =>
    rw [valid] at g
    specialize ih g.1
    have h := g.2.scale t
    simp only [orig,samp,eval_extend,run_batch,rounded]
    cases l <;> simp at ih h ⊢ <;> omega

private def passes (l : Bool) (v : Weight) (s r : Tree) (x y : Nat) :=
  if l then won v s x → won v r y else won v r y → won v s x

private theorem propagate {l : Bool} {v : Weight} (inj : injective v)
    {p : PlanTree} {b : Batch} {x y : Nat}
    (g : valid l v (.step p b))
    (e : partner l v x y)
    (ok : (x ∈ b.g.xs ∧ y ∈ b.g.rs) ∨
      (x ∉ b.g.xs ∧ y ∉ b.g.rs ∧ passes l v (orig p) (samp l p) x y)) :
    passes l v (orig (.step p b)) (samp l (.step p b)) x y := by
  unfold passes
  rw [orig,samp,extendWin inj,extendWin inj]
  cases l
  · have a := scale g (v y+1)
    simp only [partner, Bool.false_eq_true, ite_false, orig, samp] at a e ⊢
    rintro ⟨hy,hp⟩
    have h := monoEval v (extend (orig p) (batch b.g.xs b.k)) (v y+1) (v x+1) (by omega)
    refine ⟨by omega, ?_⟩
    rcases ok with ⟨hx,_⟩|⟨_,hn,old⟩
    · exact .inr hx
    · exact .inl (old (hp.resolve_right hn))
  · have a := scale g (v x+1)
    simp only [partner, ite_true, orig, samp] at a e ⊢
    rintro ⟨hx,hp⟩
    have h := monoEval v (extend (samp true p) (batch b.g.rs (rounded true b.k)))
      (v x+1) (v y+1) (by omega)
    refine ⟨by omega, ?_⟩
    rcases ok with ⟨_,hy⟩|⟨hn,_,old⟩
    · exact .inr hy
    · exact .inl (old (hp.resolve_right hn))

private theorem lift {l : Bool} {v : Weight} {p : PlanTree} (a : Test)
    (g : valid l v p) (nd : (ids (orig p)).Nodup) (inj : injective v) :
    ∀ x ∈ marks a p, x ∈ ids (orig p) ∧ ∃ y ∈ ids (samp l p), a y = !l ∧
      partner l v x y ∧ passes l v (orig p) (samp l p) x y := by
  induction p with
  | nil => simp [marks]
  | join s t hs ht =>
    rw [valid] at g
    rw [orig, ids,List.nodup_append] at nd
    intro x hx
    rw [marks, List.mem_append] at hx
    simp only [orig,samp,ids,List.mem_append]
    rcases hx with h|h
    · obtain ⟨ix,y,iy,ay,e,tr⟩ := hs g.1 nd.1 x h
      refine ⟨.inl ix,y,.inl iy,ay,e,?_⟩
      have nh : ¬ won v (orig t) x := fun h => nd.2.2 x ix x (hasKey inj _ _ h) rfl
      have ny : ¬ won v (samp l t) y := fun h =>
        nd.2.2 y ((parts g.1 a).1.1 iy) y ((parts g.2 a).1.1 (hasKey inj _ _ h)) rfl
      simpa only [passes,joinWin,nh,ny,or_false] using tr
    · obtain ⟨ix,y,iy,ay,e,tr⟩ := ht g.2 nd.2.1 x h
      refine ⟨.inr ix,y,.inr iy,ay,e,?_⟩
      have nh : ¬ won v (orig s) x := fun h => nd.2.2 x (hasKey inj _ _ h) x ix rfl
      have ny : ¬ won v (samp l s) y := fun h =>
        nd.2.2 y ((parts g.1 a).1.1 (hasKey inj _ _ h)) y ((parts g.2 a).1.1 iy) rfl
      simpa only [passes,joinWin,nh,ny,false_or] using tr
  | step p b ih =>
    have g' := g
    rw [valid] at g'
    rw [orig,(extendIds ..).nodup_iff,List.nodup_append] at nd
    intro x hx
    rw [marks,List.mem_append] at hx
    have ho := (extendIds (orig p) b.g.xs b.k).mem_iff (a := x)
    rw [orig,samp,ho]
    simp only [(extendIds ..).mem_iff,List.mem_append]
    rcases hx with h|h
    · obtain ⟨ix,y,iy,ay,e,tr⟩ := ih g'.1 nd.1 x h
      refine ⟨.inl ix,y,.inl iy,ay,e,?_⟩
      apply propagate inj g e
      exact .inr ⟨fun h => nd.2.2 x ix x h rfl,
        fun h => nd.2.2 y ((parts g'.1 a).1.1 iy) y (g'.2.sub.subset h) rfl,tr⟩
    · obtain ⟨y,iy,ay,e⟩ := g'.2.link a x h
      have ix := (g'.2.part a).subset h
      exact ⟨.inr ix,y,.inr iy,ay,e,propagate inj g e (.inl ⟨ix,iy⟩)⟩

theorem certify {l : Bool} {v : Weight} {p : PlanTree} {a : Test}
    (g : valid l v p) (nd : (ids (orig p)).Nodup) (inj : injective v)
    (ans : ∀ x ∈ ids (samp l p), a x = true ↔ won v (samp l p) x) :
    ∀ x ∈ marks a p, won v (orig p) x ↔ l = false := by
  intro x hx
  obtain ⟨_, y, hy, ay, _, ht⟩ := lift a g nd inj x hx
  specialize ans y hy
  cases l <;> simp [passes] at ht ay ans ⊢
  · exact ht (ans.mp ay)
  · intro h
    have := ans.mpr (ht h)
    simp_all

end LinearMatroid.Forest
