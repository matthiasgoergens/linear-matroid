import LinearMatroid.LinearWalk
import LinearMatroid.LinearShrink
import LinearMatroid.LinearTable
import LinearMatroid.LinearOutput
import LinearMatroid.RamSolve

namespace LinearMatroid.Ram.Fast
open Offline Comparison Two Two.Direct

abbrev Ticket := Run (Work Test)
abbrev Engine := Tree → Bool → Ticket

def direction (le : Oracle) (flip : Bool) : Oracle :=
  if flip then fun x y => le y x else le

def tiny (s : Tree) (le : Oracle) : Ticket :=
  let a := enumFast s
  let b := sort le a.val
  let c := refEval (keys b.val.val) s
  let d := makeTable c.val.rejected
  ⟨⟨d.val,b.val.calls⟩,a.steps+b.steps+cacheFactor b.val.val*c.steps+d.steps+100⟩

variable {s : Tree} {le : Oracle} {w : Weight}

theorem tiny_spec (r : Represents (ids s) le w) (inj : injective w) (l : n s ≤ block) :
    Right s w (tiny s le).val ∧ (tiny s le).steps ≤ 10^30*mass s := by
  constructor
  · simpa only [tiny,enumFast_val,sort_val,keys_eq,refEval_val,makeTable_val,
      Direct.small,indexed_eq] using small_spec r inj l
  let v := keys (sort le (ids s)).val.val
  have h : (ids s).length ≤ 8192 := by unfold block n at l; omega
  have := refEval_steps v (s:=s) h
  have p := (TwoHeap.partition v s).length_eq
  simp only [TwoHeap.BagIds,List.length_append] at p
  have := makeTable_steps (TwoHeap.reference v s).rejected
  have := enumFast_steps s
  have := sort_steps_sq le (ids s)
  have := Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 2
  have := mass_pos s
  simp only [tiny,enumFast_val,sort_factor le h,Nat.one_mul,refEval_val,Nat.reducePow,v] at *
  omega

/-- Both recursive inputs derive from the compact tree. -/
def stage (le : Oracle) (rec : Engine) (s : Tree) (flag : Bool) (len : Nat) : Ticket :=
  let o := direction le flag
  if len ≤ block then tiny s o else
    let p := build o s
    let t := sample p.val.val
    let a := rec t.val flag
    let z := marksFast p.val.val a.val.val
    let tab := makeTable z.val
    let u := remove p.val.val tab.val
    let b := rec u.val flag
    ⟨⟨fun x => tab.val x || b.val.val x,p.val.calls+a.val.calls+b.val.calls⟩,
      p.steps+t.steps+z.steps+tab.steps+u.steps+256+a.steps+b.steps⟩

def Certified (le : Oracle) (fuel : Nat) (rec : Engine) :=
  ∀ (s : Tree) (flag : Bool) (w : Weight), n s ≤ fuel → (ids s).Nodup → Two.size s = 0 →
    Represents (ids s) (direction le flag) w → injective w →
    Right s w (rec s flag).val ∧ (rec s flag).steps ≤ 10^39*mass s

theorem overhead (p : Tree) (a : Test) (hp : mass p ≤ 2*n s)
    (hc : (build le s).steps ≤ 10^36*mass s) :
    let z := marksFast p a
    let tab := makeTable z.val
    (build le s).steps+(sample p).steps+z.steps+tab.steps+(remove p tab.val).steps+256
      ≤ 10^37*mass s := by
  have := sample_linear p
  have := marksFast_steps p a
  have := marksFast_length p a
  have := makeTable_steps (marksFast p a).val
  have := removeWith_linear p (fun x => ⟨(makeTable (marksFast p a).val).val x,1⟩) 1
    (fun _ => Nat.le_refl _)
  have := n_le_mass p
  have := n_le_mass s
  have := mass_pos s
  simp only [remove,Nat.reducePow,n] at *
  omega

set_option maxHeartbeats 1000000 in
theorem stage_spec {fuel : Nat} {rec : Engine} {flag : Bool} (ih : Certified le fuel rec)
    (len : n s ≤ fuel+1) (nd : (ids s).Nodup) (cl : Two.size s = 0)
    (r : Represents (ids s) (direction le flag) w) (inj : injective w)
    (major : n s ≤ 2*Two.rank s) :
    Right s w (stage le rec s flag (n s)).val ∧
    (stage le rec s flag (n s)).steps ≤ 9*10^38*mass s := by
  simp only [stage]
  split
  · obtain ⟨a,b⟩ := tiny_spec r inj (by assumption)
    exact ⟨a,by simp only [Nat.reducePow] at *; omega⟩
  next big =>
    let o := direction le flag
    let p := Direct.batch o s
    have large := Nat.lt_of_not_ge big
    obtain ⟨eqBuild,work⟩ := build_spec nd r inj large
    obtain ⟨so,perm,costP,agree⟩ := batch_spec nd r inj (Nat.lt_of_not_ge big)
    have eq := all_eval perm agree
    have lp : n p.val = n s := perm.length_eq
    have dp : (ids p.val).Nodup := perm.nodup_iff.mpr nd
    have cp : Two.size p.val = 0 := by rw [Two.size,eq]; exact cl
    have orient : n p.val ≤ 2*Two.rank p.val := by rw [lp,Two.rank,eq]; exact major
    change 8*p.calls + 4165*cost p.val + 24998 ≤ 105*n s at costP
    obtain ⟨ct,nt,smallT,pass⟩ := Eight.pick_volume dp cp orient so
    let t := (Eight.pick p.val).1
    have sub : ids t ⊆ ids s := (Eight.pick_sub dp so).subset.trans perm.subset
    have lt : n t ≤ fuel := by
      change 8*n t ≤ n p.val + 7*cost p.val at smallT
      omega
    let first := rec t flag
    obtain ⟨correct₁,ca⟩ := ih t flag w lt nt ct
      (fun x hx y hy => r x (sub hx) y (sub hy)) inj
    let m := (Eight.pick p.val).2 first.val.val
    obtain ⟨safe,shrink⟩ := pass w rfl inj _ correct₁.2
    obtain ⟨pr,sz,restore⟩ := prune_spec p.val m dp inj safe
    have dec : 8*(n t+n (prune p.val m)) ≤ 5*n s+119*cost p.val := by
      rw [←lp]
      unfold n
      rw [pr.length_eq]
      exact shrink
    have contract : 7*(mass t+mass (prune p.val m)) ≤ 5*n s :=
      children_contract o large m dec
    have du := pr.nodup_iff.mpr (dp.filter _)
    have sub' : ids (prune p.val m) ⊆ ids s :=
      pr.subset.trans (List.filter_sublist.subset.trans perm.subset)
    let second := rec (prune p.val m) flag
    obtain ⟨correct₂,cb⟩ := ih _ flag w (by omega) du (sz.trans cp)
      (fun x hx y hy => r x (sub' hx) y (sub' hy)) inj
    have localWork := overhead p.val first.val.val (batch_mass nd r inj large) work
    simp only [eqBuild,sample_val,remove_val,makeTable_val,marksFast_val] at localWork ⊢
    constructor
    · change Right s w ⟨fun x => m x || second.val.val x,
        p.calls + first.val.calls + second.val.calls⟩
      constructor
      · have b₁ : first.val.calls ≤ 35*n t := correct₁.1
        have b₂ : second.val.calls ≤ 35*n (prune p.val m) := correct₂.1
        change p.calls + first.val.calls + second.val.calls ≤ _
        omega
      intro x hx
      have hx' := perm.symm.subset hx
      have e : hit w p.val x ↔ hit w s x := by simp only [hit,p,o,agree]
      rw [← e]
      change (m x || second.val.val x) = true ↔ _
      cases h : m x with
      | true => simp [safe x hx' h]
      | false =>
        have mem := pr.symm.subset (List.mem_filter.mpr ⟨hx',by simp [h]⟩)
        simpa using (correct₂.2 x mem).trans (restore w inj safe x h)
    · have : n s ≤ mass s := n_le_mass s
      apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add localWork ca) cb)
      simp only [Nat.reducePow]
      omega

/-- Flatten the mask before the caller probes it. -/
def freezeMask (xs : IDs) (a : Ticket) (flip : Bool) (extra : Nat) : Ticket :=
  let z := select (fun x => ⟨if flip then !a.val.val x else a.val.val x,64⟩) xs
  let b := makeTable z.val
  ⟨⟨b.val,a.val.calls⟩,extra+a.steps+z.steps+b.steps+64⟩

theorem freezeMask_spec (xs : IDs) (a : Ticket) (flip : Bool) (extra : Nat) :
    let b := freezeMask xs a flip extra
    b.steps ≤ extra+a.steps+1000*(xs.length+1) ∧ b.val.calls = a.val.calls ∧
    ∀ x ∈ xs, b.val.val x = if flip then !a.val.val x else a.val.val x := by
  let f := fun x => Run.mk (if flip then !a.val.val x else a.val.val x) 64
  refine ⟨?_,rfl,?_⟩
  · have := select_steps f xs 64 (fun _ => Nat.le_refl _)
    have := makeTable_steps (select f xs).val
    have h : (select f xs).val.length ≤ xs.length := by
      rw [select_val]; exact List.length_filter_le _ _
    simp only [freezeMask,f] at *
    omega
  · intro x hx
    simp [freezeMask,makeTable_val,select_val,hx]

def iterate (le : Oracle) : Nat → Engine
  | 0 => fun s flag => tiny s (direction le flag)
  | f+1 => fun s flag =>
    let xs := enumFast s
    let l := scanLen xs.val
    let c := counts s
    let extra := xs.steps+l.steps+c.steps+128
    if l.val ≤ 2*c.val.rejected then
      freezeMask xs.val (stage le (iterate le f) s flag l.val) false extra
    else
      let d := dualFast s
      freezeMask xs.val (stage le (iterate le f) d.val (!flag) l.val) true (extra+d.steps)

theorem iterate_spec (le : Oracle) (fuel : Nat) : Certified le fuel (iterate le fuel) := by
  induction fuel with
  | zero =>
    intro s flag w len _ _ r inj
    obtain ⟨a,b⟩ := tiny_spec r inj (by omega)
    exact ⟨a,by simp only [iterate,Nat.reducePow] at *; omega⟩
  | succ f ih =>
    intro s flag w len nd cl r inj
    have ce : (counts s).val.rejected = Two.rank s := by rw [counts_val]; rfl
    have sl : (scanLen (ids s)).val = n s := (scanLen_spec _).1
    have := enumFast_steps s
    have := (scanLen_spec (ids s)).2
    have := counts_linear s
    have := dualFast_steps s
    have := mass_pos s
    have := n_le_mass s
    simp only [iterate,enumFast_val,sl,ce,dualFast_val]
    split
    · obtain ⟨⟨calls,ans⟩,bound⟩ := stage_spec ih len nd cl r inj (by assumption)
      obtain ⟨work,q,mask⟩ := freezeMask_spec (ids s) (stage le (iterate le f) s flag (n s)) false
        ((enumFast s).steps+(scanLen (ids s)).steps+(counts s).steps+128)
      refine ⟨⟨by rw [q]; exact calls,fun x hx => ?_⟩,?_⟩
      · rw [mask x hx]
        simp only [Bool.false_eq_true,↓reduceIte]; exact ans x hx
      · simp only [Nat.reducePow] at bound ⊢
        omega
    next minor =>
      let v := invert (ids s) w
      have rev : ∀ a ∈ ids s, ∀ b ∈ ids s, v a ≤ v b ↔ w b ≤ w a :=
        fun _ ha _ hb => invert_le w ha hb
      have inv : Represents (ids (dual s)) (direction le (!flag)) v := by
        rw [ids_dual,show direction le (!flag) = fun x y => direction le flag y x by cases flag <;> rfl]
        exact fun x hx y hy => (r y hy x hx).trans (rev x hx y hy).symm
      have l : n (dual s) = n s := by simp [n]
      have d := rank_dual s cl
      change Two.rank (dual s) + Two.rank s = n s at d
      obtain ⟨⟨calls,ans⟩,bound⟩ := stage_spec ih (by rw [l]; exact len) (by simpa) (by simpa)
        inv (invert_inj _ inj) (by omega)
      rw [l,mass_dual] at bound
      rw [l] at calls ans
      obtain ⟨work,q,mask⟩ := freezeMask_spec (ids s) (stage le (iterate le f) (dual s) (!flag) (n s)) true
        ((enumFast s).steps+(scanLen (ids s)).steps+(counts s).steps+128+(dualFast s).steps)
      refine ⟨⟨by rw [q]; exact calls,fun x hx => ?_⟩,?_⟩
      · rw [mask x hx]
        have h := ans x (by rwa [ids_dual])
        rw [hit_dual nd cl inj rev hx] at h
        simp only [↓reduceIte,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,h,Decidable.not_not]
      · simp only [Nat.reducePow] at bound ⊢
        omega

end LinearMatroid.Ram.Fast
