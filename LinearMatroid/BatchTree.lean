import LinearMatroid.Flush
import LinearMatroid.ForestRank
namespace LinearMatroid.Forest
open Offline Residual

def nkeys (s : Tree) := (ids s).length
def Safe (K : Worlds) := ∀ v, K v → injective v

namespace Sized

/-- m labels are still waiting to be compared. Reserve comparison budget
for them, and three batch slots per B labels for closing a chunk.
Six extra slots cover the two children of a branching node. -/
def Ready (B : Nat) (l : Bool) (s : Tree) (m : Nat) (K : Worlds) :=
  ¬(∃ w, K w) ∨ ∃ b, Covers l s K b ∧ b.pending.length = m ∧
    B*cost b.p + 3*m + 6*B ≤ 9*nkeys s

def Build (B : Nat) (l : Bool) (s : Tree) (K : Worlds) :=
  ∃ m, m ≤ B ∧ m ≤ nkeys s ∧
    Can K (Ready B l s m) (4*B*nkeys s - 2*B*m)

variable {B : Nat}

theorem finish [NeZero B] {l s K m} (q : Can K (Ready B l s m) (4*B*nkeys s - 2*B*m))
    (a : m ≤ 2*B) (b : m ≤ nkeys s) (_big : B < nkeys s) :
    Can K (Closed l s (9*nkeys s/B-3)) (4*B*nkeys s) := by
  have pay : 2*B*m ≤ 4*B*nkeys s := Nat.mul_le_mul (by omega) b
  refine (q.bind (m := 2*B*m) (target := Closed l s _) ?_).mono (by omega)
  intro J _ hj
  rcases hj with e|⟨u,cu,eu,hu⟩
  · exact .leaf (.inl e)
  rw [← eu]
  have slots : cost u.p + 6 ≤ 9*nkeys s / B := by
    rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (NeZero.ne B)),Nat.add_mul,
      Nat.mul_comm (cost u.p)]
    omega
  exact flushAt (cap := 2*B) cu (by omega) _ (by omega)

theorem trim {l s K m} (q : Can K (Ready B l s m) (4*B*nkeys s - 2*B*m))
    (a : m ≤ 2*B) (b : m ≤ nkeys s) (_big : B < nkeys s) :
    Build B l s K := by
  by_cases h : m ≤ B
  · exact ⟨m,h,b,q⟩
  refine ⟨0,by omega,by omega,?_⟩
  have pay : 2*B*m ≤ 4*B*nkeys s := Nat.mul_le_mul (by omega) b
  refine (q.bind (m := 2*B*m) (target := Ready B l s 0) ?_).mono (by omega)
  intro J _ hj
  rcases hj with e|⟨u,cu,eu,hu⟩
  · exact .leaf (.inl e)
  rw [← eu]
  apply (flushAt (cap := 2*B) cu (by omega) (cost u.p+3) (Nat.le_refl _)).bind (m := 0)
  intro L _ hl
  apply Can.leaf
  rcases hl with e|⟨p,hp,perm,eq⟩
  · exact .inl e
  refine .inr ⟨⟨p,[],[]⟩,⟨?_,eq⟩,rfl,?_⟩
  · simpa [Buffer.labels,Buffer.pending] using perm
  · have paid := Nat.mul_le_mul_left B hp
    rw [Nat.mul_add,Nat.mul_comm B 3] at paid
    dsimp; omega

private theorem smallBuild {l s K} (nd : (ids s).Nodup) (safe : Safe K)
    (big : B < nkeys s) (le : nkeys s ≤ 2*B) : Build B l s K := by
  apply trim (m := nkeys s) _ le (Nat.le_refl _) big
  refine ((queryAt K (ids s) le).bind (m := 0) (target := Ready B l s (nkeys s)) ?_).mono
    (by simp only [nkeys,Nat.mul_assoc]; omega)
  intro J sub agree
  apply Can.leaf
  by_cases ex : ∃ w, J w
  · obtain ⟨w,hw⟩ := ex
    obtain ⟨d,f,perm,eq⟩ := splitTree s nd w (safe w (sub w hw))
    let b : Buffer := ⟨.nil,d,batch f 0⟩
    have pe : b.pending.Perm (ids s) := by simpa [b,Buffer.pending] using perm
    refine .inr ⟨b,⟨?_,?_⟩,pe.length_eq,?_⟩
    · simpa [Buffer.labels,b,orig,ids] using pe
    · intro v hv
      refine ⟨trivial,fun t => ?_⟩
      simpa [b,Buffer.value,orig,eval,run_batch] using eq v (safe v (sub v hv)) (agree w v hw hv) t
    · simp only [b,cost]; omega
  · exact .inl ex

private theorem both [NeZero B] {l s t K} (a : Build B l s K)
    (b : ∀ J : Worlds, (∀ w, J w → K w) → Build B l t J)
    (hs : B < nkeys s) (ht : B < nkeys t) : Build B l (.join s t) K := by
  obtain ⟨m,hm,ms,q⟩ := a
  have num : nkeys (.join s t) = nkeys s + nkeys t := by simp [nkeys,ids]
  refine ⟨0,by omega,by omega,?_⟩
  rw [num,Nat.mul_add,Nat.mul_zero,Nat.sub_zero]
  apply (finish q (by omega) ms hs).bind
  intro J sj hj
  obtain ⟨n,hn,nt,r⟩ := b J sj
  apply (finish r (by omega) nt ht).bind (m := 0)
  intro L sl hl
  apply Can.leaf
  rcases hj with e|⟨p,hp,pp,ep⟩
  · exact .inl (fun ⟨w,hw⟩ => e ⟨w,sl w hw⟩)
  rcases hl with e|⟨z,hz,pz,ez⟩
  · exact .inl e
  refine .inr ⟨⟨.join p z,[],[]⟩,⟨?_,?_⟩,rfl,?_⟩
  · simpa [Buffer.labels,Buffer.pending,orig,ids] using pp.append pz
  · intro v hv
    obtain ⟨vp,eqp⟩ := ep v (sl v hv)
    obtain ⟨vz,eqz⟩ := ez v hv
    exact ⟨⟨vp,vz⟩, fun i => by simp [Buffer.value,run,orig,eval,eqp,eqz]⟩
  · have bound {c n : Nat} (large : B < n) (h : c ≤ 9*n/B - 3) :
        B*c + 3*B ≤ 9*n := by
      have pos := Nat.pos_of_ne_zero (NeZero.ne B)
      have lo : 3 ≤ 9*n/B := (Nat.le_div_iff_mul_le pos).mpr (by omega)
      have pay := (Nat.le_div_iff_mul_le pos).mp (show c + 3 ≤ 9*n/B by omega)
      rw [Nat.add_mul,Nat.mul_comm c] at pay
      exact pay
    have h₁ := bound hs hp
    have h₂ := bound ht hz
    simp only [cost,num,Nat.mul_add]; omega

private theorem side {l s t K} (a : Build B l s K)
    (safe : Safe K) (nd : (ids t).Nodup)
    (hs : B < nkeys s) (ht : nkeys t ≤ B) : Build B l (.join s t) K := by
  obtain ⟨m,hm,ms,q⟩ := a
  have num : nkeys (.join s t) = nkeys s + nkeys t := by simp [nkeys,ids]
  refine trim (m := m+nkeys t) ?_ (by omega) (by omega) (by omega)
  refine (q.bind (m := 2*B*nkeys t) (target := Ready B l (.join s t) _) ?_).mono
    (by
      have h := Nat.mul_le_mul_left B ms
      simp only [num,Nat.mul_assoc,Nat.mul_add]
      omega)
  intro J sj hj
  apply (queryAt J (ids t) (show nkeys t ≤ 2*B by omega)).bind (m := 0)
  intro L sl agree
  apply Can.leaf
  by_cases ex : ∃ w, L w
  · obtain ⟨w,hw⟩ := ex
    rcases hj with e|⟨u,cu,eu,hu⟩
    · exact (e ⟨w,sl w hw⟩).elim
    obtain ⟨d,f,perm,eq⟩ := splitTree t nd w (safe w (sj w (sl w hw)))
    let z : Buffer := ⟨u.p,u.d++d,u.u++batch f 0⟩
    have pe : z.pending.Perm (u.pending ++ ids t) := by
      simp only [z,Buffer.pending,keys_append,keys_batch,List.append_assoc]
      apply List.Perm.append_left
      rw [← List.append_assoc]
      apply List.Perm.trans (List.perm_append_comm.append_right f)
      rw [List.append_assoc]
      exact perm.append_left _
    refine .inr ⟨z,⟨?_,?_⟩,by simpa [eu,nkeys] using pe.length_eq,?_⟩
    · apply (pe.append_left (ids (orig u.p))).trans
      rw [← List.append_assoc]
      exact cu.perm.append_right _
    · intro v hv
      obtain ⟨ok,vo⟩ := cu.ok v (sl v hv)
      have vf := eq v (safe v (sj v (sl v hv))) (agree w v hw hv)
      refine ⟨ok,fun i => ?_⟩
      simp only [z,Buffer.value,run_append,run_batch,Nat.sub_zero,vf,eval]
      exact congrArg (· + _) (vo i)
    · simp only [z,num]; omega
  · exact .inl ex

private theorem swap {l s t K} (q : Build B l (.join s t) K) : Build B l (.join t s) K := by
  have eq : nkeys (.join t s) = nkeys (.join s t) := by simp [nkeys,ids,Nat.add_comm]
  obtain ⟨m,hm,ms,r⟩ := q
  refine ⟨m,hm,by omega,?_⟩
  rw [eq]
  apply r.bind (m := 0)
  intro J _ hj
  apply Can.leaf
  rcases hj with e|⟨u,cu,eu,hu⟩
  · exact .inl e
  refine .inr ⟨u,⟨cu.perm.trans List.perm_append_comm,?_⟩,eu,by omega⟩
  intro v hv
  obtain ⟨ok,vo⟩ := cu.ok v hv
  exact ⟨ok,fun i => by rw [vo]; simp [eval,Nat.add_comm]⟩

theorem build (B : Nat) [NeZero B] (l : Bool) (s : Tree) (K : Worlds) (nd : (ids s).Nodup) (safe : Safe K)
    (big : B < nkeys s) : Build B l s K := by
  have pos := Nat.pos_of_ne_zero (NeZero.ne B)
  induction s generalizing K with
  | nil => simp [nkeys,ids] at big
  | pop s ih =>
    obtain ⟨m,hm,ms,q⟩ := ih K nd safe big
    refine ⟨m,hm,ms,?_⟩
    apply q.bind (m := 0)
    intro J _ hj
    apply Can.leaf
    rcases hj with e|⟨u,cu,eu,hu⟩
    · exact .inl e
    refine .inr ⟨⟨u.p,u.d,u.u++[none]⟩,⟨?_,?_⟩,?_,hu⟩
    · simpa [Buffer.labels,Buffer.pending,ids] using cu.perm
    · intro v hv
      obtain ⟨ok,vo⟩ := cu.ok v hv
      exact ⟨ok,fun i => by
        simp only [Buffer.value,run_append,run,eval]
        exact congrArg (· - 1) (vo i)⟩
    · simpa [Buffer.pending] using eu
  | push s x ih =>
    by_cases mid : nkeys (.push s x) ≤ 2*B
    · exact smallBuild nd safe big mid
    have num : nkeys (.push s x) = nkeys s + 1 := rfl
    obtain ⟨m,hm,ms,q⟩ := ih K (List.nodup_cons.mp nd).2 safe (by omega)
    refine trim (m := m+1) ?_ (by omega) (by omega) big
    refine (q.bind (m := 0) (target := Ready B l (.push s x) (m+1)) ?_).mono
      (by simp only [num,Nat.mul_assoc,Nat.mul_add,Nat.mul_one]; omega)
    intro J _ hj
    apply Can.leaf
    rcases hj with e|⟨u,cu,eu,hu⟩
    · exact .inl e
    refine .inr ⟨⟨u.p,u.d,u.u++[some x]⟩,⟨?_,?_⟩,?_,?_⟩
    · have hp : (u.labels ++ [x]).Perm (x :: ids s) :=
        List.perm_append_comm.trans (cu.perm.append_left [x])
      simpa [Buffer.labels,Buffer.pending,ids] using hp
    · intro v hv
      obtain ⟨ok,vo⟩ := cu.ok v hv
      exact ⟨ok,fun i => by
        simp only [Buffer.value,run_append,run,eval]
        exact congrArg (· + _) (vo i)⟩
    · simp [Buffer.pending] at eu ⊢; omega
    · dsimp; omega
  | join s t ih it =>
    by_cases mid : nkeys (.join s t) ≤ 2*B
    · exact smallBuild nd safe big mid
    have num : nkeys (.join s t) = nkeys s + nkeys t := by simp [nkeys,ids]
    obtain ⟨ds,dt,_⟩ := List.nodup_append.mp nd
    by_cases hs : B < nkeys s
    · by_cases ht : B < nkeys t
      · exact both (ih K ds safe hs) (fun J sj => it J dt (fun v hv => safe v (sj v hv)) ht) hs ht
      · exact side (ih K ds safe hs) safe dt hs (by omega)
    · exact swap (side (it K dt safe (by omega)) safe ds (by omega) (by omega))

end Sized

abbrev Ready := Sized.Ready 1024
abbrev Build := Sized.Build 1024

theorem finish {l s K m} (q : Can K (Ready l s m) (4096*nkeys s - 2048*m))
    (a : m ≤ 2048) (b : m ≤ nkeys s) (big : 1024 < nkeys s) :
    Can K (Closed l s (9*nkeys s/1024-3)) (4096*nkeys s) :=
  Sized.finish q a b big

theorem trim {l s K m} (q : Can K (Ready l s m) (4096*nkeys s - 2048*m))
    (a : m ≤ 2048) (b : m ≤ nkeys s) (big : 1024 < nkeys s) :
    Build l s K :=
  Sized.trim q a b big

theorem build (l : Bool) (s : Tree) (K : Worlds) (nd : (ids s).Nodup) (safe : Safe K)
    (big : 1024 < nkeys s) : Build l s K :=
  Sized.build 1024 l s K nd safe big

theorem batchTree (l : Bool) (s : Tree) (K : Worlds) (nd : (ids s).Nodup) (safe : Safe K)
    (big : 1024 < nkeys s) :
    Can K (Closed l s (9*nkeys s/1024-3)) (4096*nkeys s) := by
  obtain ⟨_,hm,ms,q⟩ := build l s K nd safe big
  exact finish q (by omega) ms big

theorem batchLarge (l : Bool) (s : Tree) (K : Worlds) (nd : (ids s).Nodup) (safe : Safe K)
    (big : 32768 < nkeys s) :
    Can K (Closed l s (nkeys s / 2048)) (131072*nkeys s) := by
  obtain ⟨_,hm,ms,q⟩ := Sized.build 32768 l s K nd safe big
  apply (Sized.finish q (by omega) ms big).bind (m := 0)
  intro J _ hj
  apply Can.leaf
  rcases hj with e|⟨p,hp,pp,ep⟩
  · exact .inl e
  · exact .inr ⟨p,by omega,pp,ep⟩

end LinearMatroid.Forest
