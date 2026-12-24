import LinearMatroid.TwoInvariant
import LinearMatroid.LinearRun

namespace LinearMatroid.MeldTrace

open Sync

def fresh (t : Two.Tree) : Contents :=
  let b := TwoHeap.reference id t
  ⟨b.live,b.rejected⟩

private theorem filtered_perm {xs ys : List Nat} (nd : xs.Nodup) (ny : ys.Nodup)
    (sub : ys ⊆ xs) (f : Nat → Bool)
    (h : ∀ x ∈ xs, x ∈ xs.filter f ↔ x ∈ ys) :
    (xs.filter f).Perm ys := by
  apply (List.perm_ext_iff_of_nodup (nd.filter _) ny).mpr
  intro x
  exact ⟨fun hx => (h x (List.mem_filter.mp hx).1).mp hx,
    fun hy => (h x (sub hy)).mpr hy⟩

/-- A fresh tree can be evaluated by the executable two-ended classifier.
Both lists retained by the sync interface agree up to permutation. -/
theorem fast_fresh (t : Two.Tree) (nd : (Two.ids t).Nodup) :
    let a := Ram.Fast.classify t (fun x y => decide (x ≤ y))
    a.steps ≤ 10^40 * Two.mass t ∧ a.val.calls ≤ 70*(Two.ids t).length ∧
      Sync.Same ⟨a.val.live,a.val.rejected⟩ (fresh t) := by
  have rep : Comparison.Represents (Two.ids t) (fun x y => decide (x ≤ y)) id :=
    by intro x hx y hy; simp
  obtain ⟨work,calls,h⟩ := Ram.Fast.classify_correct nd rep
  have e := TwoHeap.ordered_reference t (Decision.encode (Two.ids t) id) id
    (Decision.strict _ _) (by
      intro x hx y hy
      rw [Decision.ordered id hx hy]
      simp only [id]
      omega)
  rw [e] at h
  have p := TwoHeap.partition id t
  have dis := p.nodup_iff.mpr nd
  simp only [TwoHeap.BagIds,List.nodup_append] at dis
  have subL : (TwoHeap.reference id t).live ⊆ Two.ids t :=
    fun _ hx => p.subset (by simp [TwoHeap.BagIds,hx])
  have subR : (TwoHeap.reference id t).rejected ⊆ Two.ids t :=
    fun _ hx => p.subset (by simp [TwoHeap.BagIds,hx])
  refine ⟨work,calls,?_⟩
  simp only [Sync.Same,fresh,Ram.Fast.classify,Ram.enumFast_val,Ram.Fast.collect_val] at h ⊢
  exact ⟨filtered_perm nd dis.1.2.1 subL _ (fun x hx => (h x hx).2.1),
    filtered_perm nd dis.2.1 subR _ (fun x hx => (h x hx).1)⟩

/-- On legal histories the classifier determines even the arrival order.
Repeated occurrence IDs are outside the cost theorem. -/
def arrive (t : Two.Tree) : Contents :=
  if (Two.ids t).Nodup then
    let a := (Ram.Fast.classify t (fun x y => decide (x ≤ y))).val
    ⟨a.live,a.rejected⟩
  else fresh t

theorem arrive_ok (t : Two.Tree) : Same (arrive t) (fresh t) := by
  unfold arrive
  split
  next h => exact (fast_fresh t h).2.2
  next => exact same_refl _

@[simp] theorem arrive_len (t : Two.Tree) :
    (arrive t).live.length = (fresh t).live.length := (arrive_ok t).1.length_eq
@[simp] theorem arrive_count (t : Two.Tree) (x : Nat) :
    (arrive t).live.count x = (fresh t).live.count x := (arrive_ok t).1.count_eq x

end LinearMatroid.MeldTrace
