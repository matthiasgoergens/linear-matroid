import LinearMatroid.TwoCache
import LinearMatroid.TwoPack
import LinearMatroid.TwoBinary

/-! Execution of the bottom-up walk. A pending path contains at most
972 labels after trimming. The amortised invariant also bounds the
number of batches emitted, including batches with no fresh labels. -/
namespace LinearMatroid.Two.Direct
open Offline Comparison

abbrev n (s : Tree) := (ids s).length
abbrev block := 972

structure Buffer where
  base : Tree
  path : Wrap
  calls : Nat

def close (le : Oracle) (b : Buffer) : Work Tree :=
  let a := order le (labels b.path)
  let idx := indexed a.val
  ⟨packPath idx.lookup b.base b.path,b.calls+a.calls⟩

def trim (le : Oracle) (b : Buffer) : Buffer :=
  if (labels b.path).length ≤ block then b else
    let p := close le b
    ⟨p.val,.nil,p.calls⟩

def extend (le : Oracle) (b : Buffer) (t : Tree) (k j : Nat) :=
  trim le ⟨b.base,.step b.path t k j,b.calls⟩

def fork (le : Oracle) (a b : Buffer) : Buffer :=
  let p := close le a
  let q := close le b
  ⟨.join p.val q.val,.nil,p.calls+q.calls⟩

def walk (le : Oracle) : Tree → Buffer
  | .nil => ⟨.nil,.nil,0⟩
  | .batch s _ k j => extend le (walk le s) .nil k j
  | .join s t =>
    if n (.join s t) ≤ 2*block then trim le ⟨.nil,.step .nil (.join s t) 0 0,0⟩
    else if block < n s then
      if block < n t then fork le (walk le s) (walk le t)
      else extend le (walk le s) t 0 0
    else extend le (walk le t) s 0 0

def batch (le : Oracle) (s : Tree) := close le (walk le (binarize s))

variable {le : Oracle} {w : Weight} {s t : Tree} {b : Buffer}

private structure Ready (w : Weight) (s : Tree) (b : Buffer) : Prop where
  sorted : Sorted (fun v => v = w) b.base
  perm : (ids b.base ++ labels b.path).Perm (ids s)
  budget : b.calls + block*(labels b.path).length ≤ block*n s
  potential : block*cost b.base + 6*(labels b.path).length + 12*block ≤ 18*n s
  same : ∀ i, feed (cheap w i) (eval (cheap w i) b.base) b.path = eval (cheap w i) s

private def Built (w : Weight) (s : Tree) (b : Buffer) :=
  Ready w s b ∧ (labels b.path).length ≤ block

private theorem close_spec (r : Represents (ids s) le w) (inj : injective w)
    (nd : (ids s).Nodup) (h : Ready w s b) (lim : (labels b.path).length ≤ 2*block) :
    let p := close le b
    Sorted (fun v => v = w) p.val ∧ (ids p.val).Perm (ids s) ∧ p.calls ≤ block*n s ∧
    block*cost p.val + 6*(labels b.path).length + 6*block ≤ 18*n s ∧
    ∀ i, eval (cheap w i) p.val = eval (cheap w i) s := by
  have sub : labels b.path ⊆ ids s := fun _ hm => h.perm.subset (List.mem_append_right _ hm)
  have du := (List.nodup_append.mp (h.perm.nodup_iff.mpr nd)).2.1
  have rep : Represents (labels b.path) le w := fun x hx y hy => r x (sub hx) y (sub hy)
  obtain ⟨bound,agr⟩ := local_order rep inj lim
  obtain ⟨sort,p,c,e⟩ := packPath_spec _ (strict _) _ _ du w inj h.sorted agr
  simp only [close,indexed_eq]
  refine ⟨sort,p.trans h.perm,Nat.le_trans (Nat.add_le_add_left bound _) h.budget,?_,
    fun i => (e i).trans (h.same i)⟩
  have z := h.potential
  simp only [block] at *
  omega

private theorem trim_spec (r : Represents (ids s) le w) (inj : injective w)
    (nd : (ids s).Nodup) (h : Ready w s b) (lim : (labels b.path).length ≤ 2*block) :
    Built w s (trim le b) := by
  rw [trim]
  split
  · exact ⟨h,by assumption⟩
  next big =>
    obtain ⟨sort,p,budget,c,e⟩ := close_spec r inj nd h lim
    refine ⟨⟨sort,by simpa [labels] using p,by simpa [labels] using budget,?_,e⟩,by simp [labels]⟩
    simp only [labels,List.length_nil,block] at *
    omega

private theorem terminal (r : Represents (ids s) le w) (inj : injective w)
    (nd : (ids s).Nodup) (big : block < n s) (small : n s ≤ 2*block) :
    Built w s (trim le ⟨.nil,.step .nil s 0 0,0⟩) := by
  apply trim_spec r inj nd _ (by simpa [labels] using small)
  refine ⟨trivial,by simp [ids,labels],by simp [labels,n],?_,fun i => ?_⟩
  · simp only [cost,labels,List.nil_append,block,n] at *
    omega
  have h := live_le (cheap w i) s
  rw [←size_eq (cheap w i)] at h
  simp only [feed,eval,act,plus]
  generalize eval (cheap w i) s = a at *
  cases a
  simp at *
  omega

private theorem extend_spec {z : Tree} (r : Represents (ids z) le w) (inj : injective w)
    (nd : (ids z).Nodup) (h : Built w s b) (k j : Nat) (small : n t ≤ block)
    (perm : (ids s ++ ids t).Perm (ids z))
    (eq : ∀ f, act (plus (eval f s) (eval f t)) 0 0 k j = eval f z) :
    Built w z (extend le b t k j) := by
  have len : n z = n s + n t := by simpa only [n,List.length_append] using perm.length_eq.symm
  obtain ⟨⟨so,p,a,c,e⟩,l⟩ := h
  apply trim_spec r inj nd _ (by simp only [labels,List.length_append]; unfold n at small; omega)
  refine ⟨so,?_,?_,?_,fun i => ?_⟩
  · rw [labels,←List.append_assoc]; exact (p.append_right _).trans perm
  · rw [labels,List.length_append,len]; simp only [n,block] at *; omega
  · rw [labels,List.length_append,len]; simp only [n,block] at *; omega
  · rw [feed,e,eq]

private theorem walk_spec (binary : Binary s) (nd : (ids s).Nodup)
    (r : Represents (ids s) le w) (inj : injective w) (big : block < n s) :
    Built w s (walk le s) := by
  induction binary with
  | nil => simp [n,ids] at big
  | leaf => simp [n,ids,block] at big
  | @pop s k j _ ih =>
    rw [walk]
    simp only [ids,List.append_nil,n] at nd r big
    apply extend_spec (s:=s) (by simpa [ids]) inj (by simpa [ids]) (ih nd r big) k j
      (by simp [n,ids]) (by simp [ids])
    intro f; simp [eval,plus]
  | @join s t _ _ ia ib =>
    rw [walk]
    split
    · exact terminal r inj nd big (by assumption)
    next large =>
      obtain ⟨ds,dt,_⟩ := List.nodup_append.mp nd
      have rs : Represents (ids s) le w := fun x hx y hy =>
        r x (List.mem_append_left _ hx) y (List.mem_append_left _ hy)
      have rt : Represents (ids t) le w := fun x hx y hy =>
        r x (List.mem_append_right _ hx) y (List.mem_append_right _ hy)
      have len : n (.join s t) = n s + n t := by simp [n,ids]
      have merge (f : Test) :
          act (plus (eval f s) (eval f t)) 0 0 0 0 = eval f (.join s t) := by
        have a := live_le f s
        have d := live_le f t
        rw [←size_eq f] at a d
        simp only [act,eval,plus,TwoEndpoints.Counts.mk.injEq]; omega
      split
      next a =>
        split
        next d =>
          obtain ⟨ha,la⟩ := ia ds rs a
          obtain ⟨hb,lb⟩ := ib dt rt d
          obtain ⟨sa,pa,ba,ca,ea⟩ := close_spec rs inj ds ha (by omega)
          obtain ⟨sb,pb,bb,cb,eb⟩ := close_spec rt inj dt hb (by omega)
          refine ⟨⟨⟨sa,sb⟩,by simpa [fork,ids,labels] using pa.append pb,?_,?_,fun i => ?_⟩,
            by simp [fork,labels]⟩
          · simp only [fork,labels,List.length_nil,len,block] at *; omega
          · simp only [fork,cost,labels,List.length_nil,len,block] at *; omega
          · simp only [fork,feed,eval,ea,eb]
        next d => exact extend_spec r inj nd (ia ds rs a) 0 0 (by omega) (.refl _) merge
      next a =>
        apply extend_spec r inj nd (ib dt rt (by omega)) 0 0 (by omega) List.perm_append_comm
        intro f
        rw [←merge]
        congr 1
        simp only [plus,Nat.add_comm]

theorem batch_spec (nd : (ids s).Nodup) (r : Represents (ids s) le w)
    (inj : injective w) (big : block < n s) :
    let p := batch le s
    Sorted (fun v => v = w) p.val ∧ (ids p.val).Perm (ids s) ∧
    p.calls ≤ block*n s ∧ 54*cost p.val ≤ n s ∧
    ∀ i, eval (cheap w i) p.val = eval (cheap w i) s := by
  obtain ⟨b,e,g⟩ := binarize_spec s
  have len : n (binarize s) = n s := congrArg List.length e
  have d : (ids (binarize s)).Nodup := by rwa [e]
  have rep : Represents (ids (binarize s)) le w := by rwa [e]
  obtain ⟨h,l⟩ := walk_spec b d rep inj (by omega)
  obtain ⟨so,p,c,a,f⟩ := close_spec rep inj d h (by omega)
  rw [len] at c a
  refine ⟨so,by rwa [e] at p,c,?_,fun i => (f i).trans (g _)⟩
  unfold batch
  unfold block at a
  omega

end LinearMatroid.Two.Direct
