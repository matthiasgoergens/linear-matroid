import LinearMatroid.TwoPathBags
import LinearMatroid.TwoBinary
import LinearMatroid.TwoBuffer
import LinearMatroid.TwoPath
import LinearMatroid.TwoSolve

/-! A buffer stores a closed base and an open path of small side trees.
The potential charges six units per pending label, B per emitted batch
and 12B reserved for closing both children at a fork. -/
namespace LinearMatroid.Two
open Offline

private abbrev n (s : Tree) := (ids s).length
private def Safe (K : Worlds) := ∀ v, K v → injective v
private def Void (K : Worlds) := ¬ ∃ v, K v

variable {B : Nat}

private def Ready (B : Nat) (s : Tree) (m : Nat) (K : Worlds) :=
  Void K ∨ ∃ p u, Sorted K p ∧ (ids p ++ labels u).Perm (ids s) ∧
    (labels u).length = m ∧ B*cost p + 6*m + 12*B ≤ 18*n s ∧
    ∀ v, K v → ∀ i, feed (cheap v i) (eval (cheap v i) p) u = eval (cheap v i) s

private def Build (B : Nat) (s : Tree) (K : Worlds) :=
  ∃ m, m ≤ B ∧ m ≤ n s ∧ Can K (Ready B s m) (B*(n s-m))

private def Closed (B : Nat) (s : Tree) (r : Nat) (K : Worlds) :=
  Void K ∨ ∃ p, Sorted K p ∧ (ids p).Perm (ids s) ∧ B*cost p + r ≤ 18*n s ∧
    ∀ v, K v → ∀ i, eval (cheap v i) p = eval (cheap v i) s

private theorem close {s : Tree} {m r : Nat} {K : Worlds} (nd : (ids s).Nodup)
    (safe : Safe K) (q : Can K (Ready B s m) (B*(n s-m))) (le : m ≤ 2*B)
    (lt : m ≤ n s) (pay : r ≤ 6*m+6*B) : Can K (Closed B s r) (B*n s) := by
  refine (q.bind (m:=B*m) (target:=Closed B s r) ?_).mono (by rw [←Nat.mul_add,Nat.sub_add_cancel lt]; exact Nat.le_refl _)
  intro J sub hj
  rcases hj with e|⟨p,u,sp,pu,eu,bu,hu⟩
  · exact .leaf (.inl e)
  rw [←eu]
  apply (queryBound B J (labels u) (fun v hv => safe v (sub _ hv)) (by omega)).bind (m:=0)
  intro L sl known
  apply Can.leaf
  by_cases ex : ∃ w, L w
  · obtain ⟨w,hw⟩ := ex
    have du := (List.nodup_append.mp (pu.nodup_iff.mpr nd)).2.1
    obtain ⟨t,st,pt,ct,et⟩ := compressSix hw (safe w (sub _ (sl w hw))) p
      (sp.weaken sl) u du known
    have cc := Nat.mul_le_mul_left B ct
    rw [Nat.mul_add,Nat.mul_comm B 6] at cc
    exact .inr ⟨t,st,pt.trans pu,by omega,fun v hv i => (et v hv i).trans (hu v (sl v hv) i)⟩
  · exact .inl ex

private theorem trim {s : Tree} {m : Nat} {K : Worlds} (nd : (ids s).Nodup)
    (safe : Safe K) (q : Can K (Ready B s m) (B*(n s-m))) (le : m ≤ 2*B)
    (lt : m ≤ n s) : Build B s K := by
  by_cases h : m ≤ B
  · exact ⟨m,h,lt,q⟩
  refine ⟨0,by omega,by omega,?_⟩
  apply (close (r:=12*B) nd safe q le lt (by omega)).bind (m:=0)
  intro J _ hj
  apply Can.leaf
  rcases hj with e|⟨p,sp,pp,cp,ep⟩
  · exact .inl e
  exact .inr ⟨p,.nil,sp,by simpa [labels] using pp,rfl,by omega,ep⟩

private theorem terminal {s : Tree} {K : Worlds} (nd : (ids s).Nodup)
    (safe : Safe K) (big : B < n s) (small : n s ≤ 2*B) : Build B s K := by
  apply trim (m:=n s) nd safe _ small (Nat.le_refl _)
  apply Can.leaf
  refine .inr ⟨.nil,.step .nil s 0 0,trivial,by simp [labels,ids],by simp [labels,n],
    by simp only [cost]; omega,fun v hv i => ?_⟩
  have h := live_le (cheap v i) s
  rw [← size_eq (cheap v i)] at h
  simp only [feed,eval,act,plus]
  generalize eval (cheap v i) s = a at *
  cases a
  simp at *
  omega

private theorem finish {s : Tree} {K : Worlds} (nd : (ids s).Nodup) (safe : Safe K)
    (q : Build B s K) : Can K (Closed B s (6*B)) (B*n s) := by
  obtain ⟨m,l,t,b⟩ := q
  exact close nd safe b (by omega) t (by omega)

private theorem fork {s t : Tree} {K : Worlds} (safe : Safe K) (ds : (ids s).Nodup)
    (dt : (ids t).Nodup) (a : Build B s K)
    (b : ∀ J : Worlds, (∀ v, J v → K v) → Build B t J) : Build B (.join s t) K := by
  refine ⟨0,by omega,by omega,?_⟩
  have len : n (.join s t) = n s + n t := by simp [n,ids]
  rw [Nat.sub_zero,len,Nat.mul_add]
  apply (finish ds safe a).bind
  intro J sj hj
  apply (finish dt (fun v hv => safe v (sj v hv)) (b J sj)).bind (m:=0)
  intro L sl hl
  apply Can.leaf
  rcases hj with e|⟨p,sp,pp,cp,ep⟩
  · exact .inl (fun ⟨w,hw⟩ => e ⟨w,sl w hw⟩)
  rcases hl with e|⟨q,sq,pq,cq,eq⟩
  · exact .inl e
  refine .inr ⟨.join p q,.nil,⟨sp.weaken sl,sq⟩,by simpa [labels,ids] using pp.append pq,
    rfl,by rw [cost,len,Nat.mul_add]; omega,fun v hv i => ?_⟩
  rw [feed,eval,eval,ep v (sl v hv),eq v hv]

private theorem extend {s z : Tree} {K : Worlds} (nd : (ids z).Nodup) (safe : Safe K)
    (q : Build B s K) (t : Tree) (k j : Nat) (le : n t ≤ B)
    (perm : (ids s ++ ids t).Perm (ids z))
    (eq : ∀ f, act (plus (eval f s) (eval f t)) 0 0 k j = eval f z) : Build B z K := by
  have e : n z = n s+n t := by simpa only [n,List.length_append] using perm.length_eq.symm
  obtain ⟨m,l,h,b⟩ := q
  apply trim (m:=m+n t) nd safe _ (by omega) (by omega)
  rw [show n z - (m + n t) = n s-m by omega]
  apply b.bind (m:=0)
  intro J _ hj
  apply Can.leaf
  rcases hj with a|⟨p,u,sp,pu,lu,cu,eu⟩
  · exact .inl a
  refine .inr ⟨p,.step u t k j,sp,?_,by simp [labels,lu,n],by omega,fun v hv i => ?_⟩
  · rw [labels,←List.append_assoc]; exact (pu.append_right _).trans perm
  rw [feed,eu v hv,eq]

private theorem build (pos : 0 < B) {s : Tree} (b : Binary s) (nd : (ids s).Nodup)
    (K : Worlds) (safe : Safe K) (big : B < n s) : Build B s K := by
  induction b generalizing K with
  | nil => simp [n,ids] at big
  | leaf => simp [n,ids] at big; omega
  | @pop s k j _ ih =>
    have len : n (.batch s [] k j) = n s := by simp [n,ids]
    have ds : (ids s).Nodup := by simpa [ids] using nd
    apply extend nd safe (ih ds K safe (by omega)) .nil k j (by simp [n,ids])
    · simp [ids]
    · intro f; simp [eval,plus]
  | @join s t _ _ ia ib =>
    have len : n (.join s t) = n s + n t := by simp [n,ids]
    by_cases mid : n (.join s t) ≤ 2*B
    · exact terminal nd safe big mid
    obtain ⟨ds,dt,_⟩ := List.nodup_append.mp nd
    have merge (f : Test) :
        act (plus (eval f s) (eval f t)) 0 0 0 0 = eval f (.join s t) := by
      have a := live_le f s
      have d := live_le f t
      rw [← size_eq f] at a d
      simp only [act,eval,plus,TwoEndpoints.Counts.mk.injEq]; omega
    by_cases a : B < n s
    · by_cases d : B < n t
      · exact fork safe ds dt (ia ds K safe a)
          (fun J sj => ib dt J (fun v hv => safe v (sj v hv)) d)
      exact extend nd safe (ia ds K safe a) t 0 0 (by omega) (.refl _) merge
    apply extend nd safe (ib dt K safe (by omega)) s 0 0 (by omega) List.perm_append_comm
    intro f
    rw [←merge]
    congr 1
    simp only [plus,Nat.add_comm]

/-- Whole-tree batching with arbitrary positive block size. The tree
returned on a comparison branch works for every ordering on that branch. -/
theorem batch_bound (B : Nat) (pos : 0 < B) (s : Tree) (nd : (ids s).Nodup)
    (big : B < (ids s).length) :
    Can injective (fun J => ¬ (∃ w, J w) ∨ ∃ p : Tree,
      Sorted J p ∧ (ids p).Perm (ids s) ∧ B*cost p + 6*B ≤ 18*(ids s).length ∧
      ∀ v, J v → ∀ t, eval (cheap v t) p = eval (cheap v t) s)
      (B*(ids s).length) := by
  obtain ⟨t,b,e,eq⟩ := binary s
  have dt : (ids t).Nodup := by rwa [e]
  have l : n t = (ids s).length := congrArg List.length e
  rw [←l]
  apply (finish dt (fun _ h => h) (build pos b dt injective (fun _ h => h) (by omega))).bind (m:=0)
  intro J _ hj
  apply Can.leaf
  rcases hj with a|⟨p,sp,pp,cp,ep⟩
  · exact .inl a
  exact .inr ⟨p,sp,by rwa [e] at pp,by omega,fun v hv i => (ep v hv i).trans (eq _)⟩

theorem batching : Batching := by
  intro s nd big
  apply (batch_bound 1408 (by decide) s nd big).bind (m:=0)
  intro J _ hj
  apply Can.leaf
  rcases hj with a|⟨p,sp,pp,cp,ep⟩
  · exact .inl a
  exact .inr ⟨p,sp,pp,by omega,ep⟩

end LinearMatroid.Two

namespace LinearMatroid.TwoHeap
open Offline Two

/-- The three labelled bags agree, with at most Bn comparisons. The
stronger batch inequality implies the 22n/B bound in TWOPATH.md. -/
theorem batch_bags (B : Nat) (pos : 0 < B) (s : Tree) (nd : (ids s).Nodup)
    (big : B < (ids s).length) :
    Can injective (fun J => ¬ (∃ w, J w) ∨ ∃ p : Tree,
      Sorted J p ∧ (ids p).Perm (ids s) ∧ B*(cost p + 6) ≤ 18*(ids s).length ∧
      ∀ v, J v → Same (reference v p) (reference v s))
      (B*(ids s).length) := by
  apply (batch_bound B pos s nd big).bind (m:=0)
  intro J sub hj
  apply Can.leaf
  rcases hj with a|⟨p,sp,pp,cp,ep⟩
  · exact .inl a
  exact .inr ⟨p,sp,pp,by rwa [Nat.mul_add,Nat.mul_comm B 6],
    fun v hv => same_of_eval (sub v hv) (ep v hv)⟩

end LinearMatroid.TwoHeap
