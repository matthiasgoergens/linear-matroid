import LinearMatroid.MeldRun
import LinearMatroid.MeldBlocks

/-! Instantiate both the upper and lower bounds on the same queue syntax.
The input length is 2*b*k+k, with b*k actual deletions and k reports. -/
namespace LinearMatroid.MeldTight
open Sync MeldTrace MeldLower

def edits (p : Program) (ops : Ops) := ops.foldl Program.edit p

theorem edit_spec (p : Program) (ops : Ops) :
    exactState (edits p ops) = ops.foldl step (exactState p) ∧
    reports (edits p ops) = reports p ∧
    length (edits p ops) = length p + ops.length ∧
    requests (edits p ops) = requests p + pops ops ∧
    (edits p ops).labels = p.labels ++ ops.flatMap arrivals := by
  induction ops generalizing p with
  | nil => simp [edits,pops]
  | cons op ops ih =>
    have h := ih (.edit p op)
    rw [show edits p (op::ops) = edits (.edit p op) ops by rfl]
    simp only [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,exactState,reports,length,requests,
      Program.labels,List.foldl_cons,List.flatMap_cons,List.append_assoc,List.length_cons]
    cases op <;> simp [pops] <;> omega

def history (ins : Bag) (b : Nat) : Nat → Program
  | 0 => edits .empty (ins.map Sync.Mod.ins)
  | i+1 => .ask (edits (history ins b i) (List.replicate b Sync.Mod.pop)) .reveal

theorem spec (ins : Bag) (b i : Nat) :
    let p := history ins b i
    exactState p = MeldBlocks.state ins b i ∧
    reports p = (List.range i).map (MeldBlocks.report ins b) ∧
    length p = ins.length + i*b + i ∧ requests p = i*b ∧ p.labels = ins := by
  induction i with
  | zero =>
    have e : (ins.map Sync.Mod.ins).flatMap arrivals = ins := by
      induction ins <;> simp_all [arrivals]
    obtain ⟨a,c,d,f,g⟩ := edit_spec .empty (ins.map Sync.Mod.ins)
    simp only [history,a,c,d,f,g,e,pops_ins,MeldBlocks.state,MeldBlocks.initial,
      exactState,reports,length,requests,Program.labels,Sync.run]
    simp
  | succ i ih =>
    have e : (List.replicate b Sync.Mod.pop).flatMap arrivals = [] := by
      clear ih
      induction b <;> simp_all [List.replicate_succ,arrivals]
    have w : pops (List.replicate b Sync.Mod.pop) = b := by
      simp [pops]
    obtain ⟨a,c,d,f,g⟩ := edit_spec (history ins b i) (List.replicate b Sync.Mod.pop)
    obtain ⟨u,v,l,r,k⟩ := ih
    simp only [history,exactState,reports,length,requests,Program.labels,a,c,d,f,g,e,w,u,v,l,r,k,
      List.range_succ,List.map_append,List.map_cons,List.map_nil,List.length_replicate,
      List.append_nil,Nat.succ_mul,MeldBlocks.state,MeldBlocks.report,MeldBlocks.batch,
      MeldBlocks.reveal]
    simp [MeldTrace.read]
    omega

def family (xs : Rows) (k b : Nat) := history (MeldBlocks.insertions xs k b) b k

def output (xs : Rows) (k b : Nat) : Report := fun i =>
  (((reports (family xs k b))[i]?).getD []).map (MeldBlocks.decode xs b)

theorem sizes {xs : Rows} {k b : Nat} (v : Valid k b xs) :
    let p := family xs k b
    p.labels.Nodup ∧ length p = k*b + k*b + k ∧ requests p = k*b ∧
    (reports p).length = k := by
  obtain ⟨_,r,l,d,j⟩ := spec (MeldBlocks.insertions xs k b) b k
  have h := MeldBlocks.insertion_perm v
  simp only [family,r,l,d,j,h.length_eq,List.length_range,List.length_map]
  exact ⟨h.nodup_iff.mpr List.nodup_range,trivial,trivial,trivial⟩

theorem lower {l b : Nat} {t : Tree}
    (ok : ∀ xs, Valid (2^(l+1)) b xs → ∀ i < 2^(l+1),
      (MeldLower.run xs t i).Perm (output xs (2^(l+1)) b i)) :
    b * 2^(l+1) * l ≤ 2 * depth t := by
  apply MeldBlocks.lower
  intro xs v i hi
  specialize ok xs v i hi
  rw [output,family,(spec ..).2.1,List.getElem?_map,List.getElem?_range hi] at ok
  exact ok

/-- The full upper-bound expression on this family is within a constant
factor of worst-case depth, including the linear term. -/
theorem matching {l b : Nat} {t : Tree} (hl : 1 ≤ l) (hb : 1 ≤ b)
    (ok : ∀ xs, Valid (2^(l+1)) b xs → ∀ i < 2^(l+1),
      (MeldLower.run xs t i).Perm (output xs (2^(l+1)) b i))
    {xs : Rows} (v : Valid (2^(l+1)) b xs) :
    let p := family xs (2^(l+1)) b
    length p + requests p * ((reports p).length + 1).log2 ≤ 12 * depth t := by
  obtain ⟨_,n,d,k⟩ := sizes v
  simp only [n,d,k]
  have a := lower ok
  rw [Nat.mul_comm b] at a
  have u : 2^(l+1) + 1 ≤ 2^(l+2) := by
    rw [Nat.pow_succ 2 (l+1)]
    have : 0 < 2^(l+1) := Nat.two_pow_pos _
    omega
  have r := MeldForest.log_mono u
  rw [Nat.log2_two_pow] at r
  have := Nat.mul_le_mul_left (2^(l+1)*b) r
  rw [Nat.mul_add] at this
  have x := Nat.mul_le_mul_left (2^(l+1)) hb
  have y := Nat.mul_le_mul_left (2^(l+1)*b) hl
  omega

end LinearMatroid.MeldTight
