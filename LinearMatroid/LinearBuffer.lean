import LinearMatroid.LinearPack
import LinearMatroid.LinearSample
import LinearMatroid.RamWalk

namespace LinearMatroid.Ram.Fast
open Offline Comparison Two Two.Direct Two.Direct.WalkMeter

def path : Wrap → Run IDs
  | .nil => ⟨[],12⟩
  | .step u s _ _ =>
    let a := path u
    let b := enumFast s
    let c := append a.val b.val
    ⟨c.val,a.steps+b.steps+c.steps+48⟩

@[simp] theorem path_val (u : Wrap) : (path u).val = labels u := by
  induction u <;> simp_all [path,labels]

theorem path_steps {u : Wrap} (h : (labels u).length ≤ 8192) :
    (path u).steps ≤ 200000*span u+12 := by
  induction u with
  | nil => simp [path,span]
  | step u s k j ih =>
    have := append_steps (path u).val (enumFast s).val
    have := enumFast_steps s
    simp only [path,path_val,span,labels,List.length_append] at *
    have := ih (by omega)
    omega

def beginRun (le : Oracle) (s : Tree) : Run Buffer :=
  let a := enumFast s
  let p := sort le a.val
  let t := terminalRun (keys p.val.val) s
  ⟨⟨t.val,.nil,p.val.calls⟩,a.steps+p.steps+cacheFactor p.val.val*t.steps+64⟩

def flush (le : Oracle) (b : Buffer) (m : Nat) : Run (Work Tree) :=
  let a := path b.path
  let p := sort le a.val
  let t := packFast (keys p.val.val) b.base m b.path
  ⟨⟨t.val,b.calls+p.val.calls⟩,a.steps+p.steps+cacheFactor p.val.val*t.steps+64⟩

@[simp] theorem begin_val (le : Oracle) (s : Tree) : (beginRun le s).val = start le s := by
  simp only [beginRun,start,enumFast_val,terminalRun_val,keys_eq,sort_val,indexed_eq]

@[simp] theorem flush_val (le : Oracle) (b : Buffer) :
    (flush le b (Two.size b.base)).val = close le b := by
  simp only [flush,close,path_val,packFast_val,keys_eq,sort_val,indexed_eq]

theorem begin_steps (le : Oracle) {s : Tree} (h : n s ≤ 8192) :
    (beginRun le s).steps ≤ 10^28*mass s := by
  have := enumFast_steps s
  have := sort_steps_sq le (ids s)
  have := terminalRun_steps (keys (sort le (ids s)).val.val) h
  have := Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 2
  have := mass_pos s
  simp only [beginRun,enumFast_val,sort_factor le h,Nat.one_mul,Nat.reducePow,n] at *
  omega

theorem flush_steps (le : Oracle) (b : Buffer) (m : Nat) (h : (labels b.path).length ≤ 8192) :
    (flush le b m).steps ≤ 10^31*(span b.path+1) := by
  have := path_steps h
  have := sort_steps_sq le (labels b.path)
  have := packFast_steps (keys (sort le (labels b.path)).val.val) b.base m h
  have := Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 2
  simp only [flush,path_val,sort_factor le h,Nat.one_mul,Nat.reducePow] at *
  omega

structure Saved where
  buf : Buffer
  live : Nat
  pending : Nat

def save (b : Buffer) := Saved.mk b (Two.size b.base) (labels b.path).length

def push (le : Oracle) (a : Saved) (t : Tree) (k j len live : Nat) : Run Saved :=
  let b := Buffer.mk a.buf.base (.step a.buf.path t k j) a.buf.calls
  let l := a.pending+len
  if l ≤ block then ⟨⟨b,a.live,l⟩,128⟩ else
    let q := flush le b a.live
    ⟨⟨⟨q.val.val,.nil,q.val.calls⟩,live,0⟩,q.steps+192⟩

def potential (b : Buffer) := 10^31*span b.path

theorem push_spec (le : Oracle) (b : Buffer) (t : Tree) (k j live : Nat)
    (lim : (labels b.path).length+n t ≤ 8192)
    (same : (extend le b t k j).path = .nil → Two.size (extend le b t k j).base = live) :
    (push le (save b) t k j (n t) live).val = save (extend le b t k j) ∧
    (push le (save b) t k j (n t) live).steps + potential (extend le b t k j) ≤
      potential b + 10^32*(mass t+1) := by
  let c := Buffer.mk b.base (.step b.path t k j) b.calls
  have l : (labels c.path).length = (labels b.path).length + n t := by simp [c,labels,n]
  have z := flush_steps le c (Two.size c.base) (by omega)
  have e : extend le b t k j = trim le c := rfl
  rw [e,trim,l] at same ⊢
  simp only [push,save]
  by_cases h : (labels b.path).length+n t ≤ block <;> simp only [h,ite_true,ite_false] at same ⊢
  · refine ⟨?_,?_⟩
    · simp only [l]; rfl
    · simp only [c,potential,span,Nat.reducePow]; omega
  · specialize same trivial
    have a : (flush le c (Two.size c.base)).val = close le c := flush_val le c
    constructor
    · change Saved.mk ⟨(flush le c (Two.size c.base)).val.val,.nil,
          (flush le c (Two.size c.base)).val.calls⟩ live 0 = _
      rw [a,←same]
      rfl
    · simp only [potential,c,span,Nat.reducePow] at z ⊢
      omega

def combine (le : Oracle) (a b : Saved) (live : Nat) : Run Saved :=
  let p := flush le a.buf a.live
  let q := flush le b.buf b.live
  ⟨⟨⟨.join p.val.val q.val.val,.nil,p.val.calls+q.val.calls⟩,live,0⟩,p.steps+q.steps+128⟩

theorem combine_spec (le : Oracle) (a b : Buffer) (live : Nat)
    (ha : (labels a.path).length ≤ block) (hb : (labels b.path).length ≤ block)
    (same : (fork le a b).path = .nil → Two.size (fork le a b).base = live) :
    (combine le (save a) (save b) live).val = save (fork le a b) ∧
    (combine le (save a) (save b) live).steps + potential (fork le a b) ≤
      potential a + potential b + 10^32 := by
  constructor
  · rw [←same rfl]
    simp only [combine,save,flush_val,fork,labels]; rfl
  · have := flush_steps le a (Two.size a.base) (by unfold block at ha; omega)
    have := flush_steps le b (Two.size b.base) (by unfold block at hb; omega)
    simp only [combine,save,potential,fork,span,Nat.reducePow] at *
    omega

end LinearMatroid.Ram.Fast
