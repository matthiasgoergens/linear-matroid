import LinearMatroid.RamPack
namespace LinearMatroid.Ram
open Offline Comparison Two Two.Direct Two.Direct.WalkMeter

def pathIds : Wrap → Run IDs
  | .nil => ⟨[],12⟩
  | .step u s _ _ =>
    let a := pathIds u
    let b := enumIds s
    let c := append a.val b.val
    ⟨c.val,a.steps+b.steps+c.steps+48⟩

@[simp] theorem pathIds_val (u : Wrap) : (pathIds u).val = labels u := by
  induction u <;> simp_all [pathIds,labels]

theorem pathIds_steps (u : Wrap) : (pathIds u).steps ≤ 2000*(span u+1)^2 := by
  induction u with
  | nil => simp [pathIds,span]
  | step u s k j ih =>
    have := append_steps (pathIds u).val (enumIds s).val
    have := enumIds_steps s
    have := span_labels u
    simp only [pathIds,pathIds_val,span,Nat.pow_two,Nat.add_mul,Nat.mul_add,
      Nat.one_mul,Nat.mul_one] at *
    omega

def lengthRun (s : Tree) : Run Nat :=
  let a := enumIds s
  let l := scanLen a.val
  ⟨l.val,a.steps+l.steps+24⟩

@[simp] theorem length_val (s : Tree) : (lengthRun s).val = n s := by
  simp only [lengthRun,(scanLen_spec _).1,enumIds_val,n]

theorem sq_cap {m B : Nat} (h : m ≤ B) : (m+1)^2 ≤ sq B :=
  by rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)

theorem length_steps {s : Tree} {B : Nat} (h : mass s ≤ B) :
    (lengthRun s).steps ≤ 2000*sq B := by
  have := enumIds_steps s
  have := n_le_mass s
  have := sq_cap h
  have : B+1 ≤ sq B := large
  simp only [lengthRun,(scanLen_spec _).2,enumIds_val]
  omega

def startRun (le : Oracle) (s : Tree) : Run Buffer :=
  let a := enumIds s
  let p := sort le a.val
  let t := terminalRun (keys p.val.val) s
  ⟨⟨t.val,.nil,p.val.calls⟩,a.steps+p.steps+cacheFactor p.val.val*t.steps+64⟩

def closeRun (le : Oracle) (b : Buffer) : Run (Work Tree) :=
  let a := pathIds b.path
  let p := sort le a.val
  let t := pack (keys p.val.val) b.base b.path
  ⟨⟨t.val,b.calls+p.val.calls⟩,a.steps+p.steps+cacheFactor p.val.val*t.steps+64⟩

def extendRun (le : Oracle) (b : Buffer) (s : Tree) (k j : Nat) : Run Buffer :=
  let u := Wrap.step b.path s k j
  let a := pathIds u
  let l := scanLen a.val
  let c := Buffer.mk b.base u b.calls
  if l.val ≤ block then ⟨c,a.steps+l.steps+80⟩ else
    let p := closeRun le c
    ⟨⟨p.val.val,.nil,p.val.calls⟩,a.steps+l.steps+p.steps+112⟩

def forkRun (le : Oracle) (a b : Buffer) : Run Buffer :=
  let p := closeRun le a
  let q := closeRun le b
  ⟨⟨.join p.val.val q.val.val,.nil,p.val.calls+q.val.calls⟩,p.steps+q.steps+80⟩

@[simp] theorem start_val (le : Oracle) (s : Tree) : (startRun le s).val = start le s := by
  simp only [startRun,start,enumIds_val,terminalRun_val,keys_eq,sort_val,indexed_eq]

@[simp] theorem close_val (le : Oracle) (b : Buffer) : (closeRun le b).val = close le b := by
  simp only [closeRun,close,pathIds_val,pack_val,keys_eq,sort_val,indexed_eq]

@[simp] theorem extend_val (le : Oracle) (b : Buffer) (s : Tree) (k j : Nat) :
    (extendRun le b s k j).val = extend le b s k j := by
  simp only [extendRun,extend,trim,(scanLen_spec _).1,pathIds_val]
  split <;> simp only [close_val]

@[simp] theorem fork_val (le : Oracle) (a b : Buffer) :
    (forkRun le a b).val = fork le a b := by
  simp only [forkRun,fork,close_val]

variable {B : Nat}

theorem start_steps (le : Oracle) {s : Tree} (h : mass s ≤ B) (l : n s ≤ 8192) :
    (startRun le s).steps ≤ 10^27*sq B := by
  have := enumIds_steps s
  have := sort_steps_sq le (ids s)
  have := terminalRun_steps (keys (sort le (ids s)).val.val) l
  have := sq_cap h
  have := sq_cap (Nat.le_trans (n_le_mass _) h)
  have : B+1 ≤ sq B := large
  simp only [startRun,enumIds_val,sort_factor le l,Nat.one_mul,Nat.reducePow] at *
  omega

theorem close_steps (le : Oracle) {b : Buffer} (h : mass b.base ≤ B)
    (u : span b.path ≤ B) (l : (labels b.path).length ≤ 8192) :
    (closeRun le b).steps ≤ 10^29*sq B := by
  have := pathIds_steps b.path
  have := sort_steps_sq le (labels b.path)
  have := pack_steps (keys (sort le (labels b.path)).val.val) h u l
  have := sq_cap u
  have := sq_cap (Nat.le_trans (span_labels _) u)
  have : B+1 ≤ sq B := large
  simp only [closeRun,pathIds_val,sort_factor le l,Nat.one_mul,Nat.reducePow] at *
  omega

theorem extend_steps (le : Oracle) {b : Buffer} {s : Tree} (k j : Nat)
    (h : mass b.base ≤ B) (u : span (.step b.path s k j) ≤ B)
    (l : (labels b.path).length+n s ≤ 8192) :
    (extendRun le b s k j).steps ≤ 10^30*sq B := by
  let v := Wrap.step b.path s k j
  have lv : (labels v).length ≤ 8192 := by simpa [v,labels,n] using l
  have := close_steps le (b:=⟨b.base,v,b.calls⟩) h u lv
  have := pathIds_steps v
  have := sq_cap u
  have := span_labels v
  have : B+1 ≤ sq B := large
  simp only [extendRun,(scanLen_spec _).2,pathIds_val,Nat.reducePow,v] at *
  split <;> simp only <;> omega

def visitRun (le : Oracle) : Tree → Run Buffer
  | .nil => ⟨⟨.nil,.nil,0⟩,32⟩
  | .batch s _ k j =>
    let a := visitRun le s
    let b := extendRun le a.val .nil k j
    ⟨b.val,a.steps+b.steps+80⟩
  | .join s t =>
    let x := lengthRun s
    let y := lengthRun t
    let base := x.steps+y.steps+128
    if x.val+y.val ≤ 2*block then
      let p := startRun le (.join s t)
      ⟨p.val,base+p.steps⟩
    else if block < x.val then
      let a := visitRun le s
      if block < y.val then
        let b := visitRun le t
        let p := forkRun le a.val b.val
        ⟨p.val,base+a.steps+b.steps+p.steps⟩
      else
        let p := extendRun le a.val t 0 0
        ⟨p.val,base+a.steps+p.steps⟩
    else
      let b := visitRun le t
      let p := extendRun le b.val s 0 0
      ⟨p.val,base+b.steps+p.steps⟩

theorem join_len (s t : Tree) : n (.join s t) = n s + n t := by simp [n,ids]

@[simp] theorem visit_val (le : Oracle) (s : Tree) : (visitRun le s).val = walk le s := by
  induction s with
  | nil => rfl
  | batch s xs k j ih => simp [visitRun,walk,ih]
  | join s t ia ib =>
    simp only [visitRun,walk,length_val,join_len]
    split <;> simp only [ia,ib,start_val]
    split
    · split <;> simp only [fork_val,extend_val]
    · simp only [extend_val]

variable {s : Tree} {le : Oracle} {w : Weight}

private theorem end_cap (bin : Binary s) (nd : (ids s).Nodup)
    (r : Represents (ids s) le w) (inj : injective w)
    (big : block < n s) (h : 2*mass s ≤ B) :
    (closeRun le (walk le s)).steps ≤ 10^29*sq B := by
  obtain ⟨m,l,_⟩ := limits bin nd r inj big h
  exact close_steps le m (Nat.le_trans (span_walk le _) h) (by unfold block at l; omega)

private theorem ext_cap (bin : Binary s) (nd : (ids s).Nodup)
    (r : Represents (ids s) le w) (inj : injective w)
    (big : block < n s) (t : Tree) (k j : Nat) (small : n t ≤ block)
    (h : 2*mass s + mass t + 1 ≤ B) :
    (extendRun le (walk le s) t k j).steps ≤ 10^30*sq B := by
  obtain ⟨m,l,_⟩ := limits bin nd r inj big (B:=B) (by omega)
  have := span_walk le s
  exact extend_steps le k j m (by rw [span]; omega) (by unfold block at *; omega)

theorem visit_steps (bin : Binary s) (nd : (ids s).Nodup)
    (r : Represents (ids s) le w) (inj : injective w)
    (big : block < n s) (h : 2*mass s ≤ B) :
    (visitRun le s).steps ≤ mass s * (10^31*sq B) := by
  have q : B+1 ≤ sq B := large
  induction bin with
  | nil => simp [n,ids] at big
  | leaf => simp [n,ids,block] at big
  | @pop s k j bin ih =>
    simp only [n,ids,List.append_nil] at nd r big
    simp only [mass,List.length_nil] at h
    have := ih nd r big (by omega)
    have := ext_cap bin nd r inj big .nil k j (by simp [n,ids]) (B:=B) (by rw [mass]; omega)
    simp only [visitRun,visit_val,mass,List.length_nil,Nat.add_mul,Nat.one_mul,Nat.reducePow] at *
    omega
  | @join s t ba bb ia ib =>
    have u := h
    rw [mass] at h
    have := length_steps (s:=s) (B:=B) (by omega)
    have := length_steps (s:=t) (B:=B) (by omega)
    simp only [visitRun,length_val]
    split
    next small =>
      have := start_steps le (s:=.join s t) (B:=B) (by omega) (by rw [join_len]; exact small)
      have z : 10^31*sq B ≤ mass (.join s t)*(10^31*sq B) :=
        Nat.le_mul_of_pos_left _ (mass_pos _)
      simp only [Nat.reducePow] at *
      omega
    next large =>
      obtain ⟨ds,dt,_⟩ := List.nodup_append.mp nd
      have rs : Represents (ids s) le w := fun x hx y hy =>
        r x (List.mem_append_left _ hx) y (List.mem_append_left _ hy)
      have rt : Represents (ids t) le w := fun x hx y hy =>
        r x (List.mem_append_right _ hx) y (List.mem_append_right _ hy)
      rw [mass,Nat.add_mul,Nat.one_mul,Nat.add_mul]
      split
      next a =>
        have := ia ds rs a (by omega)
        split
        next b =>
          have := ib dt rt b (by omega)
          have := end_cap ba ds rs inj a (B:=B) (by omega)
          have := end_cap bb dt rt inj b (B:=B) (by omega)
          simp only [forkRun,visit_val,Nat.reducePow] at *
          omega
        next b =>
          have := ext_cap ba ds rs inj a t 0 0 (by omega) (B:=B) (by omega)
          simp only [visit_val,Nat.reducePow] at *
          omega
      next a =>
        have b : block < n t := by omega
        have := ib dt rt b (by omega)
        have := ext_cap bb dt rt inj b s 0 0 (by omega) (B:=B) (by omega)
        simp only [visit_val,Nat.reducePow] at *
        omega

def batchRun (le : Oracle) (s : Tree) : Run (Work Tree) :=
  let a := binary s
  let b := visitRun le a.val
  let c := closeRun le b.val
  ⟨c.val,a.steps+b.steps+c.steps+64⟩

@[simp] theorem batch_val (le : Oracle) (s : Tree) : (batchRun le s).val = batch le s := by
  simp only [batchRun,binary_val,visit_val,close_val,Direct.batch]

theorem batch_steps (nd : (ids s).Nodup) (r : Represents (ids s) le w)
    (inj : injective w) (big : block < n s) (h : mass s ≤ B) :
    (batchRun le s).steps ≤ 10^35*(B+1)^3 := by
  obtain ⟨bin,e,_⟩ := binarize_spec s
  have d : (ids (binarize s)).Nodup := by rwa [e]
  have rep : Represents (ids (binarize s)) le w := by rwa [e]
  have b : block < n (binarize s) := by simpa [n,e] using big
  have m := binarize_mass s
  have u : 2*mass (binarize s) ≤ 8*B := by omega
  have c := end_cap bin d rep inj b u
  have a := visit_steps bin d rep inj b u
  have z := binary_linear s
  have v := Nat.mul_le_mul_right (10^31*sq (8*B)) (show mass (binarize s) ≤ 4*B by omega)
  simp only [batchRun,binary_val,visit_val,sq,Nat.pow_succ,Nat.pow_zero,
    Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at *
  simp only [← Nat.mul_assoc] at *
  omega

end LinearMatroid.Ram
