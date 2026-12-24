import LinearMatroid.MeldPotential
import LinearMatroid.MeldUnique
import LinearMatroid.MeldFresh

namespace LinearMatroid.MeldTrace
open Sync MeldSync MeldForest
noncomputable section

def Represents (f : Forest) (xs : Bag) := Canonical f ∧ (contents f).Perm xs

/-- Cost units include the actual selection depths, links, and a rank
array scan, sweep candidate volume and boundary visits on positive batches. -/
def pull (f : Forest) (b : Nat) (rs : List Sweep.Layer) : Forest × Bag × Nat :=
  let d := (Decision.remove rs b).deleted
  let y := dropMarked f d
  (y.1,d,y.2 + Decision.calls b rs + if b = 0 then 0 else
    slots (contents f).length + Sweep.volume Decision.select b rs + visitCount f d)

theorem pull_ok {f : Forest} {xs : Bag} (rep : Represents f xs)
    (nd : xs.Nodup) (b : Nat) (bound : b ≤ xs.length) :
    ∃ rs, Decision.Layout xs rs ∧
      let v := pull f b rs
      Represents v.1 (cut xs b).live ∧ v.2.1.Perm (cut xs b).deleted ∧
      v.2.2 + potential v.1 ≤ potential f + 16400 * charge xs.length b := by
  obtain ⟨rs,l,c,_,same,_,pay⟩ := sweep_rebuild f rep.1 (rep.2.nodup_iff.mpr nd) b
  have lay : Decision.Layout xs rs := ⟨l.1,l.2.trans rep.2⟩
  have eq := Decision.remove_correct lay b
  have dl := eq.2.length_eq
  simp only [cut,List.length_take,List.length_mergeSort,Nat.min_eq_left bound] at dl
  have p := (Decision.remove_correct l b).1
  have live := same.1.trans (p.symm.trans eq.1)
  refine ⟨rs,lay,⟨c,live⟩,eq.2,?_⟩
  have decr := log_mono (a:=(contents (dropMarked f (Decision.remove rs b).deleted).1).length+1)
    (b:=(contents f).length+1) (by rw [live.length_eq,rep.2.length_eq]; simp [cut])
  have calls := Decision.calls_le l.1 (Nat.le_of_eq (l.2.trans rep.2).length_eq) b
  have slot : (if b = 0 then 0 else slots (contents f).length +
      Sweep.volume Decision.select b rs + visitCount f (Decision.remove rs b).deleted)
      ≤ 14 * charge xs.length b := by
    split
    · omega
    next nz =>
      have v := visit_bound rep.1 (rep.2.nodup_iff.mpr nd) (Decision.remove_correct l b).2
      have u := Sweep.volume_charge Decision.select_correct (b:=b) (by omega) l.1
      have r := roots_le rep.1
      have z := slots_price xs.length b (by omega)
      rw [l.2.length_eq] at u
      rw [dl] at v
      rw [rep.2.length_eq] at v u r ⊢
      omega
  rw [dl,rep.2.length_eq] at pay
  simp only [pull,potential]
  omega

def pathDepth (ops : Ops) :=
  Decision.depth (Decision.tree _ (Decision.numbered ops).1)

theorem depth_bound (ops : Ops) : pathDepth ops ≤ 4096 * ops.length := by
  have n (xs : Ops) : (Residual.keys (Decision.shape xs)).length ≤ xs.length := by
    induction xs with
    | nil => simp [Decision.shape]
    | cons a xs ih => cases a <;> simp [Decision.shape] <;> omega
  have d := (Classical.choose_spec (Decision.offline _ (Decision.numbered ops).1)).2.1
  exact Nat.le_trans d (Nat.mul_le_mul_left _ (n ops))

theorem local_count (ops : Ops) :
    (Decision.evaluate ops).deleted.length + (Decision.evaluate ops).live.length ≤ ops.length := by
  have size (s : Contents) (xs : Ops) : (xs.foldl step s).deleted.length +
      (xs.foldl step s).live.length ≤ s.deleted.length + s.live.length + xs.length := by
    induction xs generalizing s with
    | nil => simp
    | cons op xs ih =>
      rw [List.foldl_cons]
      apply Nat.le_trans (ih (step s op))
      cases op <;> simp [step,cut] <;> omega
  rw [(Decision.evaluate_correct ops).2.length_eq,(Decision.evaluate_correct ops).1.length_eq]
  simpa [run] using size ⟨[],[]⟩ ops

def load (s : Contents) (ops : Ops) := s.live ++ (Decision.evaluate ops).deleted

def process (f : Forest) (s : Contents) (ops : Ops) (rs : List Sweep.Layer) :
    Forest × Bag × Nat :=
  let localResult := Decision.evaluate ops
  let pre := put localResult.deleted f
  let mid := pull pre.1 (delta s.live.length ops) rs
  let post := put localResult.live mid.1
  (post.1,mid.2.1 ++ s.deleted,pre.2 + mid.2.2 + post.2 + pathDepth ops)

theorem process_ok (f : Forest) (s : Contents) (ops : Ops)
    (rep : Represents f s.live) (nd : Distinct (.path s ops)) :
    ∃ rs, Decision.Layout (load s ops) rs ∧
      let v := process f s ops rs
      let target := flush (.path s ops)
      Represents v.1 target.live ∧ v.2.1.Perm target.deleted ∧
      v.2.2 + potential v.1 ≤ potential f + 4098 * ops.length +
        16400 * charge (load s ops).length (delta s.live.length ops) := by
  obtain ⟨c,p,h⟩ := put_ok (Decision.evaluate ops).deleted rep.1
  have pre : Represents (put (Decision.evaluate ops).deleted f).1 (load s ops) :=
    ⟨c,p.trans ((rep.2.append_left _).trans List.perm_append_comm)⟩
  have valid := delta_valid s.live ops
  rw [← (Decision.evaluate_correct ops).2.length_eq] at valid
  obtain ⟨rs,lay,good,perm,work⟩ := pull_ok pre nd _ (by simpa [load] using valid)
  obtain ⟨a,q,w⟩ := put_ok (Decision.evaluate ops).live good.1
  refine ⟨rs,lay,⟨a,q.trans ((good.2.append_left _).trans List.perm_append_comm)⟩,
    by simpa [process,flush,finish,synchronise,load] using perm.append_right s.deleted,?_⟩
  have := depth_bound ops
  have := local_count ops
  simp only [process]
  omega

def price (n : Nat) (a : Buffer) :=
  4098 * localSize a + 16400 * ((batch a).map (charge n)).sum

def ready : Buffer → Forest → Prop
  | .newTree _, f => f = []
  | .path s _, f => Represents f s.live

def freshCalls (t : Two.Tree) :=
  (Ram.Fast.classify t (fun x y => decide (x ≤ y))).val.calls

def freshStore (t : Two.Tree) := put (arrive t).live []

/-- A path chooses a layout of its existing forest after local inserts.
Fresh observations instead classify and store the survivors. -/
inductive Materialise : Buffer → Forest → Forest → Nat → Prop
  | freshTree (t : Two.Tree) :
      Materialise (.newTree t) [] (freshStore t).1
        (freshCalls t + (freshStore t).2)
  | path (f : Forest) (s : Contents) (ops : Ops) (rs : List Sweep.Layer)
      (lay : Decision.Layout (load s ops) rs)
      (del : (process f s ops rs).2.1.Perm (flush (.path s ops)).deleted) :
      Materialise (.path s ops) f (process f s ops rs).1 (process f s ops rs).2.2

theorem store (a : Buffer) (f : Forest) (r : ready a f) (nd : Distinct a)
    (n : Nat) (bound : width a ≤ n) :
    ∃ g c, Materialise a f g c ∧ Represents g (flush a).live ∧
      c + potential g ≤ potential f + price n a := by
  cases a with
  | newTree t =>
    change f = [] at r
    subst f
    have ok := (fast_fresh t nd).2.1
    have l := fresh_le t
    have m := Two.n_le_mass t
    obtain ⟨c,p,b⟩ := put_ok (arrive t).live (f:=[]) (by simp [Canonical,Sound])
    rw [arrive_len] at b
    rw [show contents [] = [] by rfl,List.append_nil] at p
    refine ⟨_,_,.freshTree t,⟨c,p⟩,?_⟩
    simp only [price,localSize,batch,List.map_nil,List.sum_nil,freshStore,freshCalls]
    omega
  | path s ops =>
    obtain ⟨rs,lay,c,d,w⟩ := process_ok f s ops r nd
    have l : (load s ops).length ≤ n := by
      rw [width] at bound
      rw [load,List.length_append]
      have := local_count ops
      omega
    have h := charge_mono l (delta s.live.length ops)
    refine ⟨_,_,.path f s ops rs lay d,c,?_⟩
    simp only [price,localSize,batch,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega

def cost (n : Nat) (ts : List Buffer) := (ts.map (price n)).sum

theorem split_cost (n : Nat) (ts : List Buffer) :
    cost n ts = 4098 * (ts.map localSize).sum +
      16400 * ((ts.flatMap batch).map (charge n)).sum := by
  induction ts with
  | nil => simp [cost]
  | cons a ts ih =>
    change price n a + cost n ts = _
    rw [ih]
    simp only [price,List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,
      List.sum_append,Nat.mul_add]
    omega

theorem total_cost (p : Program) :
    cost (length p) (tasks p) ≤ 4098*(4*length p+2) +
      16400 * (requests p * (2 + (reports p).length.log2) + 2*length p) := by
  rw [split_cost,task_batches]
  have h := bounds p
  have l := linear_inputs p
  generalize (reports p).length = k at *
  by_cases hk : k = 0
  · have e : batches p = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [e]; omega
  have b := charge_sum (length p) k (by omega) (batches p)
  have u := Nat.mul_le_mul_right (2+k.log2) (show (batches p).sum ≤ requests p by omega)
  have v := Nat.mul_le_mul_right (length p / k) (show (batches p).length ≤ 2*k by omega)
  rw [Nat.mul_assoc] at v
  have := Nat.mul_div_le (length p) k
  omega

end
end LinearMatroid.MeldTrace
