import LinearMatroid.TwoCompile
import LinearMatroid.TwoFacts

/-!
The three final sets of an arbitrary meldable heap, defined independently
using the operational semantics of sorted batches. Two closed calls suffice.
The threshold counts in TwoCore are proved correct for this semantics,
including underflow at either end.
-/
namespace LinearMatroid.TwoHeap
open Offline Two Decision
open TwoCompile (cnt cnt_append cnt_perm member triple arrange)

structure Bags where
  rejected : IDs
  live : IDs
  accepted : IDs

def merge (x y : Bags) : Bags :=
  ⟨x.rejected ++ y.rejected, x.live ++ y.live, x.accepted ++ y.accepted⟩

def sorted (w : Weight) (xs : IDs) := xs.mergeSort (fun x y => decide (w x ≤ w y))

def step (w : Weight) (b : Bags) (xs : IDs) (k j : Nat) : Bags :=
  let z := sorted w (b.live ++ xs)
  let r := z.drop k
  let m := r.length - j
  ⟨b.rejected ++ z.take k, r.take m, b.accepted ++ r.drop m⟩

def reference (w : Weight) : Tree → Bags
  | .nil => ⟨[],[],[]⟩
  | .join a b => merge (reference w a) (reference w b)
  | .batch s xs k j => step w (reference w s) xs k j

def BagIds (b : Bags) := b.accepted ++ b.live ++ b.rejected

theorem partition (w : Weight) (s : Tree) :
    (BagIds (reference w s)).Perm (ids s) := by
  induction s with
  | nil => exact .refl _
  | join s t ih jh => exact (triple ..).symm.trans (ih.append jh)
  | batch s xs k j ih =>
    let b := reference w s
    let z := sorted w (b.live ++ xs)
    let m := (z.drop k).length - j
    have p : (z.take k ++ ((z.drop k).take m ++ (z.drop k).drop m)).Perm (b.live ++ xs) := by
      rw [List.take_append_drop,List.take_append_drop]
      exact List.mergeSort_perm _ _
    have old : ((b.accepted ++ (b.live ++ xs)) ++ b.rejected).Perm (ids s ++ xs) := by
      apply List.Perm.trans _ (ih.append_right xs)
      simp only [BagIds,b,List.append_assoc]
      exact (List.perm_append_comm.append_left _).append_left _
    exact (arrange p).trans old

private theorem cheap_cnt (w : Weight) (t : Nat) (xs : IDs) :
    xs.countP (cheap w t) = cnt w t xs := by
  unfold cnt
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.countP_cons,ih,List.map_cons,Sync.low_cons]
    simp [cheap]

def counts (w : Weight) (t : Nat) (b : Bags) : TwoEndpoints.Counts :=
  ⟨b.live.length,cnt w t b.rejected,cnt w t b.live,cnt w t b.accepted⟩

private theorem counts_step (w : Weight) (t : Nat) (b : Bags) (xs : IDs) (k j : Nat) :
    counts w t (step w b xs k j) = act (counts w t b) xs.length (xs.countP (cheap w t)) k j := by
  let z := sorted w (b.live ++ xs)
  let m := (z.drop k).length - j
  have p : z.Perm (b.live ++ xs) := List.mergeSort_perm _ _
  have s : (z.map w).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact (List.pairwise_mergeSort (le:=fun x y => decide (w x ≤ w y))
      (by intros; simp_all; omega) (by intros; simp; omega) (b.live ++ xs)).imp (by simp)
  have d : cnt w t (z.take k) = min k (cnt w t (b.live ++ xs)) := by
    rw [← cnt_perm p, cnt,cnt,List.map_take,Sync.low_take _ _ s]
  have h : cnt w t (z.take k) + cnt w t (z.drop k) = cnt w t (b.live ++ xs) := by
    rw [← cnt_append,List.take_append_drop,cnt_perm p]
  have f : cnt w t ((z.drop k).take m) = min m (cnt w t (z.drop k)) := by
    rw [cnt,cnt,List.map_take,List.map_drop,Sync.low_take _ _ s.drop]
  have e : cnt w t ((z.drop k).take m) + cnt w t ((z.drop k).drop m) =
      cnt w t (z.drop k) := by rw [← cnt_append,List.take_append_drop]
  have g : m = b.live.length + xs.length - k - j := by
    unfold m
    rw [List.length_drop,p.length_eq,List.length_append]
  have r : ((z.drop k).take m).length = m := by simp [m]
  change counts w t ⟨b.rejected ++ z.take k, (z.drop k).take m,
    b.accepted ++ (z.drop k).drop m⟩ = _
  simp only [counts,act,cheap_cnt,cnt_append,TwoEndpoints.Counts.mk.injEq,r] at *
  omega

theorem evaluation (w : Weight) (t : Nat) (s : Tree) :
    eval (cheap w t) s = counts w t (reference w s) := by
  induction s with
  | nil => rfl
  | join s u ih jh =>
    simp only [eval,reference,ih,jh,plus,counts,merge,List.length_append,cnt_append]
  | batch s xs k j ih => rw [eval,reference,ih,counts_step]

end LinearMatroid.TwoHeap

namespace LinearMatroid.TwoHeap
open Offline Two Decision
open TwoCompile (cnt cnt_append member)

/-- Empty the heap exclusively by maxima or exclusively by minima. -/
def finish (minima : Bool) (s : Tree) :=
  Tree.batch s [] (if minima then size s else 0) (if minima then 0 else size s)

@[simp] theorem finish_ids (minima : Bool) (s : Tree) :
    ids (finish minima s) = ids s := by simp [finish,ids]

@[simp] theorem finish_size (minima : Bool) (s : Tree) :
    size (finish minima s) = 0 := by
  cases minima <;> simp [finish,Two.size,eval,act]

theorem min_hit {w : Weight} (inj : injective w) (s : Tree) (x : Nat) :
    hit w (finish true s) x ↔ x ∈ (reference w s).rejected ++ (reference w s).live := by
  have e (t : Nat) : (eval (cheap w t) (finish true s)).rejected =
      cnt w t ((reference w s).rejected ++ (reference w s).live) := by
    simp only [finish,ite_true,eval,act,List.countP_nil,Nat.add_zero,
      Nat.min_eq_right (live_le _ _),cnt_append]
    rw [evaluation]; rfl
  rw [hit,e,e,member inj]

theorem max_hit {w : Weight} (inj : injective w) (s : Tree) (x : Nat) :
    hit w (finish false s) x ↔ x ∈ (reference w s).rejected := by
  have e (t : Nat) : (eval (cheap w t) (finish false s)).rejected =
      cnt w t (reference w s).rejected := by
      simp [finish,eval,act]
      rw [evaluation]; rfl
  rw [hit,e,e,member inj]

def Answers (s : Tree) (w : Weight) (lo hi : Test) :=
  ∀ x ∈ ids s,
  (hi x = true ↔ x ∈ (reference w s).rejected) ∧
  (lo x = false ↔ x ∈ (reference w s).accepted) ∧
  ((lo x = true ∧ hi x = false) ↔ x ∈ (reference w s).live)

theorem recover {s : Tree} {w : Weight} {lo hi : Test}
    (nd : (ids s).Nodup) (inj : injective w)
    (left : ∀ x ∈ ids s, lo x = true ↔ hit w (finish true s) x)
    (right : ∀ x ∈ ids s, hi x = true ↔ hit w (finish false s) x) :
    Answers s w lo hi := by
  intro x hx
  have l := (left x hx).trans (min_hit inj s x)
  rw [List.mem_append] at l
  have h := (right x hx).trans (max_hit inj s x)
  have p := partition w s
  have m := p.symm.subset hx
  have dis := p.nodup_iff.mpr nd
  simp only [BagIds,List.mem_append,List.nodup_append] at m dis
  have a : x ∈ (reference w s).accepted → x ∈ (reference w s).live → False :=
    fun u v => dis.1.2.2 x u x v rfl
  have b : x ∈ (reference w s).accepted ∨ x ∈ (reference w s).live →
      x ∈ (reference w s).rejected → False := fun u v => dis.2.2 x u x v rfl
  refine ⟨h,?_⟩
  rw [Bool.eq_false_iff, Bool.eq_false_iff,ne_eq,ne_eq,h,l]
  grind

/-- The two trees are run on the same instance. No extra comparisons
are needed to decode the three membership masks from their answers. -/
theorem of_solver (C : Nat) (solve : ∀ s : Tree, (ids s).Nodup → size s = 0 →
    Can injective (Exact s) (C*(ids s).length)) (s : Tree) (nd : (ids s).Nodup) :
    ∃ l h, localTo (ids s) l ∧ localTo (ids s) h ∧ depth l + depth h ≤ 2*C*(ids s).length ∧
      ∀ w, Answers s (encode (ids s) w) (execute w l) (execute w h) := by
  have one (m : Bool) : ∃ c, localTo (ids s) c ∧ depth c ≤ C*(ids s).length ∧
      ∀ w, ∀ x ∈ ids s, execute w c x = true ↔ hit (encode (ids s) w) (finish m s) x := by
    have p := solve (finish m s) (by simpa) (finish_size _ _)
    unfold Exact at p
    rw [finish_ids] at p
    obtain ⟨c,l,d,r⟩ := realize (xs:=ids s)
      (R:=fun v a => ∀ x ∈ ids s, a x = true ↔ hit v (finish m s) x) p
    exact ⟨c,l,d,fun w => r w (strict _ _)⟩
  obtain ⟨l,ml,dl,rl⟩ := one true
  obtain ⟨h,mh,dh,rh⟩ := one false
  exact ⟨l,h,ml,mh,by rw [Nat.mul_assoc]; omega,fun w => recover nd (strict _ _) (rl w) (rh w)⟩

end LinearMatroid.TwoHeap
