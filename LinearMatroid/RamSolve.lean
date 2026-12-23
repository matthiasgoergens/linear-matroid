import LinearMatroid.RamWalk
import LinearMatroid.RamSample
import LinearMatroid.TwoPolynomial

namespace LinearMatroid.Ram
open Offline Comparison Two Two.Direct

structure Answer where
  mask : Nat → Run Bool
  calls : Nat
  steps : Nat

def Answer.erase (a : Answer) : Work Test := ⟨fun x => (a.mask x).val,a.calls⟩

def neg (p : Nat → Run Bool) (x : Nat) : Run Bool :=
  let a := p x
  ⟨!a.val,a.steps+16⟩

def unionMask (p q : Nat → Run Bool) (x : Nat) : Run Bool :=
  let a := p x
  if a.val then ⟨true,a.steps+16⟩ else
    let b := q x
    ⟨b.val,a.steps+b.steps+32⟩

theorem union_val (p q : Nat → Run Bool) (x : Nat) :
    (unionMask p q x).val = ((p x).val || (q x).val) := by
  cases h : (p x).val <;> simp [unionMask,h]

theorem union_steps (p q : Nat → Run Bool) (x : Nat) :
    (unionMask p q x).steps ≤ (p x).steps+(q x).steps+32 := by
  simp only [unionMask]
  split <;> simp only <;> omega

def leaf (s : Tree) (le : Oracle) : Answer :=
  let a := enumIds s
  let b := sort le a.val
  let c := refEval (keys b.val.val) s
  let zs := c.val.rejected
  ⟨fun x => member x zs,b.val.calls,a.steps+b.steps+cacheFactor b.val.val*c.steps+96⟩

abbrev Engine := Tree → Oracle → Answer

def phaseRun (rec : Engine) (s : Tree) (le : Oracle) : Answer :=
  let l := lengthRun s
  if l.val ≤ block then
    let a := leaf s le
    ⟨a.mask,a.calls,l.steps+a.steps+64⟩
  else
    let p := batchRun le s
    let t := sample p.val.val
    let a := rec t.val le
    let z := marksWith p.val.val a.mask
    let m := fun x => member x z.val
    let u := removeWith s m
    let b := rec u.val le
    ⟨unionMask m b.mask,p.val.calls+a.calls+b.calls,
      l.steps+p.steps+t.steps+z.steps+u.steps+a.steps+b.steps+256⟩

def iterate : Nat → Engine
  | 0 => leaf
  | f+1 => fun s le =>
    let l := lengthRun s
    let c := counts s
    let base := l.steps+c.steps+128
    if l.val ≤ 2*c.val.rejected then
      let p := phaseRun (iterate f) s le
      ⟨p.mask,p.calls,base+p.steps⟩
    else
      let d := reverseTree s
      let p := phaseRun (iterate f) d.val (fun x y => le y x)
      ⟨neg p.mask,p.calls,base+d.steps+p.steps⟩

theorem leaf_val (s : Tree) (le : Oracle) : (leaf s le).erase = small s le := by
  simp only [Answer.erase,leaf,enumIds_val,sort_val,keys_eq,member_val,
    refEval_val,Direct.small,indexed_eq]

theorem phase_val (rec : Engine) (s : Tree) (le : Oracle) :
    (phaseRun rec s le).erase = phase (fun t o => (rec t o).erase) s le := by
  simp only [phaseRun,phase,length_val]
  split
  · exact leaf_val s le
  · simp only [Answer.erase,union_val,member_val,marksWith_val,sample_val,
      removeWith_val,batch_val]
    rfl

theorem iterate_val (f : Nat) (s : Tree) (le : Oracle) :
    (iterate f s le).erase = loop f s le := by
  induction f generalizing s le with
  | zero => exact leaf_val _ _
  | succ f ih =>
    have ce : (counts s).val.rejected = Two.rank s := by rw [counts_val]; rfl
    simp only [iterate,length_val,ce,reverseTree_val,loop]
    split
    · change (phaseRun (iterate f) s le).erase = _
      simp only [phase_val,ih]
    · let rev : Oracle := fun x y => le y x
      let a := (phaseRun (iterate f) (dual s) rev).erase
      change Work.mk (fun x => !a.val x) a.calls = _
      simp only [a,phase_val,ih,rev]

/-- Prepay at most n reversing wrappers per query. -/
def solve (s : Tree) (le : Oracle) : Run (Work IDs) :=
  let xs := enumIds s
  let l := scanLen xs.val
  let a := iterate l.val s (tie le)
  let ys := select (neg a.mask) xs.val
  ⟨⟨ys.val,a.calls⟩,xs.steps+l.steps+a.steps+ys.steps+32*(l.val+1)*a.calls+128⟩

@[simp] theorem solve_val (s : Tree) (le : Oracle) : (solve s le).val = Two.Direct.solve s le := by
  simp only [solve,enumIds_val,(scanLen_spec _).1,select_val,Direct.solve,←iterate_val,neg,Answer.erase,n]

def probe (M k : Nat) := (k+1)*(100*(M+1))
def unit (M : Nat) := 10^36*(M+1)^3
def budget (M k : Nat) := (2*k+1)*unit M
def entry (M : Nat) := 10000*(M+1)^2

variable {s : Tree} {le : Oracle} {w : Weight} {f M : Nat}

def Fits (M f : Nat) :=
  ∀ {t : Tree} {o : Oracle} {v : Weight}, mass t ≤ M → n t ≤ f →
    (ids t).Nodup → Two.size t = 0 → Represents (ids t) o v → injective v →
    (iterate f t o).steps ≤ budget M (n t) ∧
    ∀ x, ((iterate f t o).mask x).steps ≤ probe M (n t)

private theorem leaf_cap (le : Oracle) (h : mass s ≤ M) (l : n s ≤ block) :
    entry M + 2000*(M+1)^2 + (leaf s le).steps + 64 ≤ budget M (n s) ∧
    ∀ x, ((leaf s le).mask x).steps + 16 ≤ probe M (n s) := by
  have ns := Nat.le_trans (n_le_mass _) h
  let w := keys (sort le (ids s)).val.val
  have z := refEval_steps w (s:=s) (by unfold block n at l; omega)
  have p := (TwoHeap.partition w s).length_eq
  simp only [TwoHeap.BagIds,List.length_append] at p
  have u : unit M ≤ budget M (n s) := Nat.le_mul_of_pos_left _ (by omega)
  have q : 100*(M+1) ≤ probe M (n s) := Nat.le_mul_of_pos_left _ (by omega)
  have cap : (ids s).length ≤ 8192 := by unfold block n at l; omega
  simp only [leaf,enumIds_val,sort_factor le cap,Nat.one_mul]
  constructor
  · have := Nat.le_trans (enumIds_steps s) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 2))
    have := Nat.le_trans (sort_steps_sq le (ids s)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right ns 1) 2))
    have := Nat.pow_le_pow_right (by omega : 0 < M+1) (by decide : 2 ≤ 3)
    have := Nat.le_self_pow (by decide : 3 ≠ 0) (M+1)
    simp only [entry,unit,Nat.reducePow,w] at *
    omega
  · intro x
    have := member_steps x (TwoHeap.reference w s).rejected
    simp only [refEval_val,w] at *
    omega

set_option maxRecDepth 8192 in
private theorem local_cost {p : Tree} (a : Answer) (h : mass s ≤ M)
    (hp : mass p ≤ 2*M) (lp : n p = n s)
    (ap : ∀ x, (a.mask x).steps ≤ probe M M) (c : Nat) (hc : c ≤ 10^35*(M+1)^3) :
    let z := marksWith p a.mask
    let m := fun x => member x z.val
    entry M + (lengthRun s).steps + c + (sample p).steps + z.steps +
      (removeWith s m).steps + 256 ≤ unit M := by
  have ns : n s ≤ M := Nat.le_trans (n_le_mass _) h
  have hl := length_steps h
  have v := marksWith_length p a.mask
  have hz := marksWith_steps p a.mask _ ap
  have hm := removeWith_linear s (fun x => member x (marksWith p a.mask).val) (24*(M+1))
    (fun x => Nat.le_trans (member_steps _ _) (by unfold n at *; omega))
  have x := Nat.mul_le_mul_right (probe M M) (show n p ≤ M by omega)
  have y := Nat.mul_le_mul_right (24*(M+1)) ns
  have d := Nat.mul_le_mul_left 1000000 (Nat.pow_le_pow_left (Nat.add_le_add_right hp 1) 3)
  have := sample_steps p
  simp only [entry,unit,probe,n,WalkMeter.sq,Nat.pow_succ,Nat.pow_zero,
    Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at *
  simp only [← Nat.mul_assoc] at *
  omega

set_option maxRecDepth 8192 in
private theorem phase_cap (ih : Fits M f)
    (h : mass s ≤ M) (len : n s ≤ f+1) (nd : (ids s).Nodup) (cl : Two.size s = 0)
    (r : Represents (ids s) le w) (inj : injective w) (major : n s ≤ 2*Two.rank s) :
    entry M + (phaseRun (iterate f) s le).steps ≤ budget M (n s) ∧
    ∀ x, ((phaseRun (iterate f) s le).mask x).steps + 16 ≤ probe M (n s) := by
  simp only [phaseRun,length_val]
  split
  next small =>
    obtain ⟨a,b⟩ := leaf_cap le h small
    have z := length_steps h
    rw [WalkMeter.sq,←Nat.pow_two] at z
    exact ⟨by simp only; omega,b⟩
  next big =>
    have large := Nat.lt_of_not_ge big
    let p := Direct.batch le s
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
    have lt : n t ≤ f := by
      change 8*n t ≤ n p.val + 7*cost p.val at smallT
      omega
    let first := (iterate f t le).erase
    have correct₁ : Right t w first := by
      unfold first
      rw [iterate_val]
      exact loop_spec f t le w lt nt ct
        (fun x hx y hy => r x (sub hx) y (sub hy)) inj
    let m := (Eight.pick p.val).2 first.val
    obtain ⟨safe,shrink⟩ := pass w rfl inj _ correct₁.2
    have cert : ∀ x ∈ ids s, m x = true → hit w s x := by
      intro x hx mx
      have z := safe x (perm.symm.subset hx) mx
      simpa only [hit,p,agree] using z
    obtain ⟨pr,sz,restore⟩ := prune_spec s m nd inj cert
    have residual : (ids (prune s m)).Perm ((ids p.val).filter (fun x => !m x)) :=
      pr.trans (perm.symm.filter _)
    have dec : 8*(n t + n (prune s m)) ≤ 5*n s + 119*cost p.val := by
      rw [←lp]
      unfold n
      rw [residual.length_eq]
      exact shrink
    have du := pr.nodup_iff.mpr (nd.filter _)
    have sub' : ids (prune s m) ⊆ ids s := pr.subset.trans List.filter_sublist.subset
    have ns : n s ≤ M := Nat.le_trans (n_le_mass _) h
    have ht : mass t ≤ M := Nat.le_trans (sample_mass_le nd r inj large) ns
    have hp : mass p.val ≤ 2*M := Nat.le_trans (batch_mass nd r inj large) (by omega)
    have hm := Nat.le_trans (mass_prune s m) h
    have dec' : n t + n (prune s m) < n s := by omega
    obtain ⟨as₁,ap⟩ := ih ht lt nt ct
      (fun x hx y hy => r x (sub hx) y (sub hy)) inj
    obtain ⟨bs,bp⟩ := ih hm (by omega) du (sz.trans cl)
      (fun x hx y hy => r x (sub' hx) y (sub' hy)) inj
    let a := iterate f t le
    let z := marksWith p.val a.mask
    let test := fun x => member x z.val
    let b := iterate f (prune s m) le
    have eraseM : (fun x => (test x).val) = m := by
      simp only [test,z,marksWith_val,member_val]
      rfl
    simp only [batch_val,sample_val,removeWith_val]
    change entry M + ((lengthRun s).steps+(batchRun le s).steps+(sample p.val).steps+
      z.steps+(removeWith s test).steps+a.steps+(iterate f (prune s (fun x => (test x).val)) le).steps+
      256) ≤ _ ∧ ∀ x, (unionMask test
        (iterate f (prune s (fun x => (test x).val)) le).mask x).steps + 16 ≤ _
    rw [eraseM]
    constructor
    · have pa : ∀ x, (a.mask x).steps ≤ probe M M := fun x =>
        Nat.le_trans (ap x) (Nat.mul_le_mul_right _ (by omega : n t + 1 ≤ M + 1))
      have loc := local_cost a h hp lp pa _ (batch_steps nd r inj large h)
      have join := Nat.mul_le_mul_right (unit M)
        (show 1 + (2*n t+1) + (2*n (prune s m)+1) ≤ 2*n s+1 by omega)
      rw [Nat.add_mul _ (2*n (prune s m)+1),Nat.add_mul 1,Nat.one_mul] at join
      change unit M + budget M (n t) + budget M (n (prune s m)) ≤ budget M (n s) at join
      change a.steps ≤ _ at as₁
      change entry M + (lengthRun s).steps + (batchRun le s).steps + (sample p.val).steps +
        z.steps + (removeWith s test).steps + 256 ≤ _ at loc
      have sum := Nat.le_trans (Nat.add_le_add (Nat.add_le_add loc as₁) bs) join
      simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using sum
    · intro x
      have up := Nat.mul_le_mul_right (100*(M+1)) (show n (prune s m)+1 ≤ n s by omega)
      have l : z.val.length ≤ n s := Nat.le_trans (marksWith_length _ _) (Nat.le_of_eq lp)
      have u : (test x).steps ≤ 24*(z.val.length+1) := member_steps _ _
      have v := union_steps test b.mask x
      specialize bp x
      change (b.mask x).steps ≤ _ at bp
      unfold probe at bp ⊢
      rw [Nat.add_mul (n s),Nat.one_mul]
      change (unionMask test b.mask x).steps + 16 ≤ _
      omega

theorem iterate_cap (M fuel : Nat) : Fits M fuel := by
  induction fuel with
  | zero =>
    intro s le w h len _ _ _ _
    obtain ⟨a,b⟩ := leaf_cap le h (by omega)
    simp only [iterate]
    exact ⟨by omega,fun x => by have := b x; omega⟩
  | succ f ih =>
    intro s le w h len nd cl r inj
    have l := length_steps h
    rw [WalkMeter.sq,←Nat.pow_two] at l
    have ms := Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 2
    have c := counts_steps s
    have d := reverseTree_steps s
    have pos : 0 < (M+1)^2 := Nat.pow_pos (by omega)
    have ce : (counts s).val.rejected = Two.rank s := by rw [counts_val]; rfl
    simp only [iterate,length_val,ce,reverseTree_val]
    split
    · obtain ⟨a,b⟩ := phase_cap ih h len nd cl r inj (by assumption)
      unfold entry at a
      simp only
      exact ⟨by omega,fun x => by have := b x; omega⟩
    next minor =>
      let v := invert (ids s) w
      have inv : Represents (ids (dual s)) (fun x y => le y x) v := by
        rw [ids_dual]
        exact fun x hx y hy => (r y hy x hx).trans (invert_le w hx hy).symm
      have eq : n (dual s) = n s := by simp [n]
      have q := rank_dual s cl
      change Two.rank (dual s) + Two.rank s = n s at q
      obtain ⟨a,b⟩ := phase_cap ih (by rwa [mass_dual]) (by omega)
        (by simpa) (by simpa) inv (invert_inj _ inj) (by omega)
      rw [eq] at a b
      unfold entry at a
      simp only
      exact ⟨by omega,b⟩

private theorem final_arith (M : Nat) :
    1000*(M+1)^2 + (16*M+8) + budget M M + (M*(probe M M+16+40)+8) +
      32*(M+1)*(35*M)+128 ≤ 10^42*(M+1)^4 := by
  simp only [budget,unit,probe,Nat.pow_succ,Nat.pow_zero,Nat.add_mul,Nat.mul_add,
    Nat.mul_one,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  simp only [← Nat.mul_assoc]
  omega

theorem solve_steps (h : mass s ≤ M) (nd : (ids s).Nodup) (cl : Two.size s = 0)
    (r : Represents (ids s) le w) : (solve s le).steps ≤ 10^42*(M+1)^4 := by
  obtain ⟨a,b⟩ := iterate_cap M (n s) h (Nat.le_refl _) nd cl (tie_spec r) (Decision.strict _ _)
  let t := iterate (n s) s (tie le)
  have ns : n s ≤ M := Nat.le_trans (n_le_mass _) h
  have p : probe M (n s) ≤ probe M M := Nat.mul_le_mul_right _ (Nat.add_le_add_right ns 1)
  have f : ∀ x, (neg t.mask x).steps ≤ probe M M+16 :=
    fun x => Nat.add_le_add_right (Nat.le_trans (b x) p) _
  have q : t.calls ≤ 35*n s := by
    change t.erase.calls ≤ _
    unfold t
    rw [iterate_val]
    exact (loop_correct _ nd cl (tie_spec r) (Decision.strict _ _)).1
  have d := select_steps _ (ids s) _ f
  have u : budget M (n s) ≤ budget M M := Nat.mul_le_mul_right _ (by omega : 2*n s+1 ≤ 2*M+1)
  have z := Nat.le_trans (enumIds_steps s)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 2))
  apply Nat.le_trans _ (final_arith M)
  simp only [solve,enumIds_val,(scanLen_spec _).1,(scanLen_spec _).2]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add z (by unfold n at ns; omega)) (Nat.le_trans a u))
    (Nat.le_trans d (Nat.add_le_add_right (Nat.mul_le_mul_right _ ns) _)))
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right ns 1))
      (Nat.le_trans q (Nat.mul_le_mul_left _ ns)))) _

theorem solve_correct (nd : (ids s).Nodup) (cl : Two.size s = 0)
    (ord : WeakOrder (ids s) le) :
    let a := solve s le
    a.steps ≤ 10^42*(mass s+1)^4 ∧ a.val.calls ≤ 35*n s ∧ a.val.val.Nodup ∧
    a.val.val.Perm (TwoHeap.reference (Decision.encode (ids s) (ranks (ids s) le)) s).accepted := by
  refine ⟨solve_steps (Nat.le_refl _) nd cl (represents ord),?_⟩
  rw [solve_val]
  exact Direct.solve_correct _ nd cl (represents ord)

end LinearMatroid.Ram
