import LinearMatroid.RamBuckets
import LinearMatroid.RamSides
import LinearMatroid.RamTree

namespace LinearMatroid.Ram
open Offline Two Two.Direct Two.Direct.WalkMeter

/-- Six bucket scans. Three nonempty arrival lists are sorted by cached
position. Fixed overhead pays for records, counters and four batches. -/
def rebuild (w : Weight) (s : Tree) (r a : IDs) (data : Data) (lo hi : Nat) : Run Tree :=
  let rr := bucket .rr data
  let aa := bucket .aa data
  let ra := bucket .ra data
  let rl := bucket .rl data
  let la := bucket .la data
  let ll := bucket .ll data
  let x := append r rr.val
  let y := append a aa.val
  let z := append rl.val la.val
  let d := isolateRun w x.val y.val
  let i := scanLen ra.val
  let j := scanLen rl.val
  let k := scanLen la.val
  let one := cachedSort w ra.val
  let two := cachedSort w z.val
  let three := cachedSort w ll.val
  let t := Tree.batch (.join s d.val) [] (lo-(j.val+i.val)) hi
  let u := Tree.batch t one.val i.val i.val
  let v := Tree.batch u two.val j.val k.val
  ⟨.batch v three.val 0 0,rr.steps+aa.steps+ra.steps+rl.steps+la.steps+ll.steps+
    x.steps+y.steps+z.steps+d.steps+i.steps+j.steps+k.steps+
    one.steps+two.steps+three.steps+512⟩

theorem rebuild_steps (w : Weight) (s : Tree) (r a : IDs) (data : Data) (lo hi : Nat)
    (h : r.length + a.length + data.length ≤ 8192) :
    (rebuild w s r a data lo hi).steps ≤ 10^25 := by
  have mid := middle_len data
  have := bucket_steps .rr data
  have := bucket_len .rr data
  have := bucket_steps .aa data
  have := bucket_len .aa data
  have := bucket_steps .ra data
  have := bucket_len .ra data
  have := bucket_steps .rl data
  have := bucket_len .rl data
  have := bucket_steps .la data
  have := bucket_len .la data
  have := bucket_steps .ll data
  have := bucket_len .ll data
  have := append_steps r (bucket .rr data).val
  have := append_steps a (bucket .aa data).val
  have := append_steps (bucket .rl data).val (bucket .la data).val
  have := isolateRun_steps w (r:=r ++ (bucket .rr data).val) (a:=a ++ (bucket .aa data).val)
    (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
  have := cachedSort_steps w (xs:=(bucket .ra data).val) (by omega)
  have := cachedSort_steps w (xs:=(bucket .ll data).val) (by omega)
  have := cachedSort_steps w (xs:=(bucket .rl data).val ++ (bucket .la data).val)
    (by rw [List.length_append]; omega)
  simp only [rebuild,append_val,(scanLen_spec _).2,Nat.reducePow] at *
  omega

def compress (w : Weight) (s : Tree) (u : Wrap) : Run Tree :=
  let b := detach w u
  let m := counts s
  let v := b.val.2.2
  let p := paints v m.val.size w
  let e := endpoints v m.val.size w
  let t := rebuild w s b.val.1 b.val.2.1 p.val e.val.rejected e.val.accepted
  ⟨t.val,b.steps+m.steps+p.steps+e.steps+t.steps+100⟩

def pack (w : Weight) (s : Tree) (u : Wrap) : Run Tree :=
  match s,u with
  | _,.nil => ⟨s,32⟩
  | .nil,.step .nil t 0 0 => let b := terminalRun w t; ⟨b.val,b.steps+64⟩
  | _,_ => let b := compress w s u; ⟨b.val,b.steps+64⟩

theorem pack_val (w : Weight) (s : Tree) (u : Wrap) :
    (pack w s u).val = packPath w s u := by
  unfold pack packPath
  split
  · rfl
  · exact terminalRun_val _ _
  · simp only [compress,rebuild,detach_val,counts_val,paints_val,endpoints_val,
      cachedSort_val,append_val,bucket_val,isolateRun_val,(scanLen_spec _).1]
    simp [packGeneral,Packing.compact,PathProof.short,Packing.put,TwoHeap.sorted,Two.size]

theorem compress_steps (w : Weight) {s : Tree} {u : Wrap} {B : Nat}
    (hs : mass s ≤ B) (hu : span u ≤ B) (h : (labels u).length ≤ 8192) :
    (compress w s u).steps ≤ 10^27*sq B := by
  let b := (detach w u).val
  let v := b.2.2
  let m := (counts s).val.size
  obtain ⟨l,t⟩ := detached_size w u
  change b.1.length + b.2.1.length + (PathProof.labels v).length = _ at l
  change v.length ≤ _ at t
  have e := endpoints_steps v m w
  have p := paints_steps v m w (by omega)
  have r := rebuild_steps w s b.1 b.2.1 (paints v m w).val
    (endpoints v m w).val.rejected (endpoints v m w).val.accepted
    (by rw [paints_val,List.length_map]; omega)
  have d := Nat.le_trans (detach_steps w h) (Nat.mul_le_mul
    (show span u+1 ≤ B+1 by omega) (show 10^26+100*span u ≤ 10^26+100*B by omega))
  have c := counts_linear s
  have a : B+1 ≤ sq B := large
  have z := span_labels u
  change (detach w u).steps + (counts s).steps + (paints v m w).steps +
    (endpoints v m w).steps + (rebuild w s b.1 b.2.1 (paints v m w).val
      (endpoints v m w).val.rejected (endpoints v m w).val.accepted).steps + 100 ≤ _
  simp only [sq,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,Nat.reducePow,
    ← Nat.mul_assoc] at *
  rw [Nat.mul_comm B 100] at d
  simp only [Nat.mul_assoc] at d ⊢
  omega

theorem pack_steps (w : Weight) {s : Tree} {u : Wrap} {B : Nat}
    (hs : mass s ≤ B) (hu : span u ≤ B) (h : (labels u).length ≤ 8192) :
    (pack w s u).steps ≤ 10^28*sq B := by
  have a : B+1 ≤ sq B := large
  unfold pack
  split
  · simp only [Nat.reducePow]; omega
  · rename_i t
    simp only [span,labels,List.nil_append] at hu h
    have := terminalRun_steps w (s:=t) h
    simp only [Nat.reducePow] at *
    omega
  · have := compress_steps w hs hu h
    simp only [Nat.reducePow] at *
    omega

end LinearMatroid.Ram
