import LinearMatroid.RamSample

/-! Linear enumeration, sampling and marking, including trees with many
empty nodes. A suffix accumulator lets each arrival be copied at most
once after scanning its own batch. No subtree output is ever recopied.
The order of the result is exactly the order used by the direct solver. -/
namespace LinearMatroid.Ram
open Offline Two

theorem sample_linear (s : Tree) : (sample s).steps ≤ 10000 * mass s := by
  have := Sampled.build_steps s
  have := mass_pos s
  simp only [sample]
  omega

/-- Right subtrees and fresh arrivals form the suffix of earlier lists.
The charges pay for tag and field reads, saved pointers, calls and return.
The callback only sees the fresh labels of the current batch. -/
private def gather (f : IDs → Run IDs) : Tree → IDs → Run IDs
  | .nil, tail => ⟨tail,8⟩
  | .join a b, tail =>
    let r := gather f b tail
    let l := gather f a r.val
    ⟨l.val,r.steps+l.steps+64⟩
  | .batch a xs _ _, tail =>
    let fresh := f xs
    let r := append fresh.val tail
    let l := gather f a r.val
    ⟨l.val,fresh.steps+r.steps+l.steps+80⟩

private theorem gather_steps (f : IDs → Run IDs) (p : Nat)
    (h : ∀ xs, (f xs).steps ≤ 160*(xs.length+1)+xs.length*p)
    (l : ∀ xs, (f xs).val.length ≤ xs.length) (s : Tree) (tail : IDs) :
    (gather f s tail).steps ≤ 300*mass s + (ids s).length*p := by
  induction s generalizing tail with
  | nil => simp [gather,mass,ids]
  | join a b ia ib =>
    specialize ia (gather f b tail).val
    specialize ib tail
    simp only [gather,mass,ids,List.length_append,Nat.add_mul]
    omega
  | batch a xs k j ih =>
    specialize ih (append (f xs).val tail).val
    have := append_steps (f xs).val tail
    specialize h xs
    specialize l xs
    simp only [gather,mass,ids,List.length_append,Nat.add_mul]
    omega

def enumFast (s : Tree) : Run IDs := gather (fun xs => ⟨xs,4⟩) s []

@[simp] theorem enumFast_val (s : Tree) : (enumFast s).val = ids s := by
  suffices ∀ tail, (gather (fun xs => ⟨xs,4⟩) s tail).val = ids s ++ tail by
    simpa [enumFast] using this []
  induction s <;> intro tail <;> simp [gather,ids, *]

theorem enumFast_steps (s : Tree) : (enumFast s).steps ≤ 1000*mass s := by
  have h := gather_steps (fun xs => ⟨xs,4⟩) 0 (by intro xs; simp; omega)
    (by simp) s []
  rw [Nat.mul_zero] at h
  unfold enumFast
  omega

/-- Every mask invocation carries its own cost. -/
def marksFastWith (s : Tree) (m : Nat → Run Bool) : Run IDs :=
  gather (Sampled.scan (some m)) s []

@[simp] theorem marksFastWith_val (s : Tree) (m : Nat → Run Bool) :
    (marksFastWith s m).val = (Eight.sampleData s).2 (fun x => (m x).val) := by
  suffices ∀ tail, (gather (Sampled.scan (some m)) s tail).val =
      (Eight.prepare s).2 (fun x => (m x).val) ++ tail by
    simpa [marksFastWith,Eight.sampleData] using this []
  induction s <;> intro tail <;> simp [gather,Sampled.scan_some,Eight.prepare, *]

theorem marksFastWith_length (s : Tree) (m : Nat → Run Bool) :
    (marksFastWith s m).val.length ≤ (ids s).length := by
  rw [marksFastWith_val,← marksWith_val]
  exact marksWith_length s m

theorem marksFastWith_steps (s : Tree) (m : Nat → Run Bool) (p : Nat)
    (h : ∀ x, (m x).steps ≤ p) :
    (marksFastWith s m).steps ≤ 300*mass s + (ids s).length*p := by
  apply gather_steps
  · intro xs
    exact Sampled.scan_steps (some m) xs p (by simpa)
  · intro xs
    rw [Sampled.scan_some]
    exact ((Eight.packet_spec xs).part _).length_le

/-- Specialisation to a unit-cost lookup, for example by label address. -/
def marksFast (s : Tree) (m : Test) : Run IDs :=
  marksFastWith s (fun x => ⟨m x,1⟩)

@[simp] theorem marksFast_val (s : Tree) (m : Test) :
    (marksFast s m).val = (Eight.sampleData s).2 m :=
  marksFastWith_val s (fun x => ⟨m x,1⟩)

theorem marksFast_perm (s : Tree) (m : Test) :
    (marksFast s m).val.Perm ((Eight.sampleData s).2 m) := by
  rw [marksFast_val]

theorem marksFast_length (s : Tree) (m : Test) :
    (marksFast s m).val.length ≤ (ids s).length :=
  marksFastWith_length s (fun x => ⟨m x,1⟩)

theorem marksFast_steps (s : Tree) (m : Test) :
    (marksFast s m).steps ≤ 10000 * mass s := by
  have a := marksFastWith_steps s (fun x => ⟨m x,1⟩) 1 (fun _ => Nat.le_refl _)
  have b := n_le_mass s
  rw [Nat.mul_one] at a
  unfold marksFast
  omega

end LinearMatroid.Ram
