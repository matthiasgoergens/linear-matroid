import LinearMatroid.TwoShape

/-! Structural work of the bottom-up walk.

Charge one unit per tree node, list cell or operation on a local bag of
at most 2 * block labels (including local sorting and indexing). The
`bounded` predicate checks this last restriction at every visited branch.
A path with no labels can still have arbitrarily many steps. The meter
therefore counts those steps separately, including quadratic copying in
`Packing.sides`, and charges a full path fold for each threshold test.

This is an upper accounting convention. For instance a pending path pays
for closing even if trim retains it. No loop over an unbounded path or
base tree is a local bag operation. -/
namespace LinearMatroid.Two.Direct
open Offline Comparison

private theorem leaves_mass (xs : IDs) : mass (leaves xs) = 4*xs.length + 1 := by
  induction xs <;> simp [leaves,mass, *] <;> omega

theorem binarize_mass (s : Tree) : mass (binarize s) ≤ 4*mass s := by
  induction s <;> simp only [binarize,mass,leaves_mass,List.length_nil] <;> omega

/-- Includes the left-spine copy at every append in `ids`. -/
def idsWork : Tree → Nat
  | .nil => 1
  | .batch s _ _ _ => idsWork s + n s + 1
  | .join s t => idsWork s + idsWork t + n s + 1

theorem idsWork_bound (s : Tree) {B : Nat} (h : mass s ≤ B) :
    idsWork s ≤ mass s * (B+1) := by
  induction s with
  | nil => simp [mass,idsWork]
  | batch s xs k j ih =>
    rw [mass] at h
    have := ih (by omega)
    have len : n s ≤ mass s := n_le_mass _
    simp only [mass,idsWork,Nat.add_mul,Nat.one_mul]
    omega
  | join s t is it =>
    rw [mass] at h
    have a := is (by omega)
    have b := it (by omega)
    have len : n s ≤ mass s := n_le_mass _
    simp only [mass,idsWork,Nat.add_mul,Nat.one_mul]
    omega

namespace WalkMeter

def span : Wrap → Nat
  | .nil => 0
  | .step u t _ _ => span u + mass t + 1

/-- In particular, the number of path colours computed by compact is
bounded by the number of pending labels even with empty side trees. -/
theorem sides_size (w : Weight) (u : Wrap) :
    let (r,a,v) := Packing.sides w u
    r.length + a.length + (PathProof.labels v).length = (labels u).length ∧
    v.length ≤ span u := by
  induction u with
  | nil => simp [Packing.sides,PathProof.labels,labels]
  | step u t k j ih =>
    have part := (TwoHeap.partition w t).length_eq
    cases e : Packing.sides w u with
    | mk r av =>
      cases av with
      | mk a v =>
        rw [e] at ih
        simp only [Packing.sides,e,TwoHeap.BagIds,PathProof.labels,labels,
          List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
          List.length_append,List.length_cons,List.length_nil,span] at part ih ⊢
        omega

/-- Scan the pending labels twice (trim and close), evaluate each side
tree once and copy the accumulated labels and list of steps. -/
def sideWork : Wrap → Nat
  | .nil => 3
  | .step u t _ _ => sideWork u + 2*idsWork t + mass t + 5*span u + 5

/-- Four colour tests, each using two evaluations, plus the endpoint
fold and the scan extracting the labels. Also charge for `size base`. -/
def closeWork (s : Tree) (u : Wrap) :=
  sideWork u + mass s + (8*(labels u).length+2)*(span u+1) + 4

theorem compact_charge (w : Weight) (s : Tree) (u : Wrap) :
    let (_,_,v) := Packing.sides w u
    sideWork u + mass s + (8*(PathProof.labels v).length+2)*(v.length+1) + 4 ≤
      closeWork s u := by
  have h := sides_size w u
  cases e : Packing.sides w u with
  | mk r av =>
    cases av with
    | mk a v =>
      rw [e] at h
      dsimp only [closeWork] at h ⊢
      have c : (8*(PathProof.labels v).length+2)*(v.length+1) ≤
          (8*(labels u).length+2)*(span u+1) := Nat.mul_le_mul (by omega) (by omega)
      omega

def pending (b : Buffer) := closeWork b.base b.path

def extendWork (b : Buffer) (t : Tree) (k j : Nat) :=
  closeWork b.base (.step b.path t k j)

def visit (le : Oracle) : Tree → Nat
  | .nil => 1
  | .batch s _ k j => visit le s + extendWork (walk le s) .nil k j + 1
  | .join s t =>
    -- Full subtree probes cover the total and both child length tests,
    -- and the possible extra enumeration of ids at start.
    3*(idsWork (.join s t) + n (.join s t) + 1) +
    if n (.join s t) ≤ 2*block then mass (.join s t) + 1
    else if block < n s then
      if block < n t then
        visit le s + visit le t + pending (walk le s) + pending (walk le t)
      else visit le s + extendWork (walk le s) t 0 0
    else visit le t + extendWork (walk le t) s 0 0

def bounded (le : Oracle) : Tree → Prop
  | .nil => True
  | .batch s _ _ _ => bounded le s ∧ (labels (walk le s).path).length ≤ block
  | .join s t =>
    if n (.join s t) ≤ 2*block then n (.join s t) ≤ 2*block
    else if block < n s then
      if block < n t then
        bounded le s ∧ bounded le t ∧ (labels (walk le s).path).length ≤ block ∧
          (labels (walk le t).path).length ≤ block
      else bounded le s ∧ (labels (walk le s).path).length + n t ≤ 2*block
    else bounded le t ∧ (labels (walk le t).path).length + n s ≤ 2*block

theorem span_walk (le : Oracle) (s : Tree) : span (walk le s).path ≤ 2*mass s := by
  induction s with
  | nil => simp [walk,span,mass]
  | batch s xs k j ih =>
    rw [walk,extend,trim]
    split <;> simp only [span,mass] <;> omega
  | join s t ia ib =>
    rw [walk]
    split
    · simp [start,span]
    · split
      · split
        · simp [fork,span]
        · rw [extend,trim]; split <;> simp only [span,mass] <;> omega
      · rw [extend,trim]; split <;> simp only [span,mass] <;> omega

theorem span_labels (u : Wrap) : (labels u).length ≤ span u := by
  induction u with
  | nil => simp [labels]
  | step u t k j ih =>
    have := n_le_mass t
    simp only [labels,span,List.length_append]
    omega

variable {B : Nat}

theorem side_bound (u : Wrap) (h : span u ≤ B) :
    sideWork u ≤ 8 * ((span u + 1) * (B+1)) := by
  induction u with
  | nil => simp [sideWork,span]; omega
  | step u t k j ih =>
    rw [span] at h
    have a := ih (by omega)
    have b := idsWork_bound t (B:=B) (by omega)
    simp only [sideWork,span,Nat.add_mul,Nat.one_mul] at a ⊢
    omega

def sq (B : Nat) := (B+1)*(B+1)

theorem large : B+1 ≤ sq B := by
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem close_bound {s : Tree} {u : Wrap} (hs : mass s ≤ B) (h : span u ≤ B) :
    closeWork s u ≤ 24*sq B := by
  have a := side_bound u h
  have b : (span u+1)*(B+1) ≤ sq B := Nat.mul_le_mul_right _ (by omega)
  have l := span_labels u
  have c : (8*(labels u).length+2)*(span u+1) ≤ 8*(B+1)*(B+1) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.mul_assoc] at c
  change _ ≤ 8 * sq B at c
  have d : B+1 ≤ sq B := large
  unfold closeWork
  omega

variable {s : Tree} {le : Oracle} {w : Weight}

theorem limits (bin : Binary s) (nd : (ids s).Nodup) (r : Represents (ids s) le w)
    (inj : injective w) (big : block < n s) (h : 2*mass s ≤ B) :
    mass (walk le s).base ≤ B ∧ (labels (walk le s).path).length ≤ block ∧
    pending (walk le s) ≤ 24*sq B := by
  obtain ⟨a,b⟩ := walk_limits bin nd r inj big
  have c := walk_mass le bin big
  have d : n s ≤ mass s := n_le_mass s
  have e := span_walk le s
  exact ⟨by omega,b,close_bound (by omega) (by omega)⟩

theorem probe (s : Tree) (h : 2*mass s ≤ B) :
    3*(idsWork s + n s + 1) ≤ 6*sq B := by
  have a := idsWork_bound s (B:=B) (by omega)
  have b : mass s*(B+1) ≤ sq B := Nat.mul_le_mul_right _ (by omega)
  have c : n s ≤ mass s := n_le_mass s
  have d : B+1 ≤ sq B := large
  omega

theorem visit_bound (bin : Binary s) (nd : (ids s).Nodup) (r : Represents (ids s) le w)
    (inj : injective w) (big : block < n s) (h : 2*mass s ≤ B) :
    bounded le s ∧ visit le s ≤ mass s * (64*sq B) := by
  have q : B+1 ≤ sq B := large
  induction bin with
  | nil => simp [n,ids] at big
  | leaf => simp [n,ids,block] at big
  | @pop s k j bin ih =>
    simp only [n,ids,List.append_nil] at nd r big
    simp only [mass,List.length_nil] at h
    obtain ⟨bs,vs⟩ := ih nd r big (by omega)
    obtain ⟨m,l,_⟩ := limits bin nd r inj big (B:=B) (by omega)
    have spanBound := span_walk le s
    have a : extendWork (walk le s) .nil k j ≤ 24*sq B :=
      close_bound m (by simp only [span,mass]; omega)
    rw [bounded,visit,mass,List.length_nil,Nat.add_zero (mass s),Nat.add_mul,Nat.one_mul]
    exact ⟨⟨bs,l⟩,by omega⟩
  | @join s t ba bb ia ib =>
    have p := probe (.join s t) h
    rw [bounded,visit]
    split
    · exact ⟨by assumption,by
        have pos := mass_pos (.join s t)
        have z : 64*sq B ≤ mass (.join s t) * (64*sq B) :=
          Nat.le_mul_of_pos_left _ pos
        omega⟩
    next large =>
      obtain ⟨ds,dt,_⟩ := List.nodup_append.mp nd
      have rs : Represents (ids s) le w := fun x hx y hy =>
        r x (List.mem_append_left _ hx) y (List.mem_append_left _ hy)
      have rt : Represents (ids t) le w := fun x hx y hy =>
        r x (List.mem_append_right _ hx) y (List.mem_append_right _ hy)
      have len : n (.join s t) = n s + n t := by simp [n,ids]
      rw [mass] at h
      rw [mass,Nat.add_mul,Nat.one_mul,Nat.add_mul]
      split
      next a =>
        obtain ⟨bs,vs⟩ := ia ds rs a (by omega)
        obtain ⟨m,l,c⟩ := limits ba ds rs inj a (B:=B) (by omega)
        split
        next b =>
          obtain ⟨bt,vt⟩ := ib dt rt b (by omega)
          obtain ⟨_,lt,ct⟩ := limits bb dt rt inj b (B:=B) (by omega)
          exact ⟨⟨bs,bt,l,lt⟩,by omega⟩
        next b =>
          have u := span_walk le s
          have e : extendWork (walk le s) t 0 0 ≤ 24*sq B :=
            close_bound m (by rw [span]; omega)
          exact ⟨⟨bs,by omega⟩,by omega⟩
      next a =>
        have b : block < n t := by omega
        obtain ⟨bt,vt⟩ := ib dt rt b (by omega)
        obtain ⟨m,l,_⟩ := limits bb dt rt inj b (B:=B) (by omega)
        have u := span_walk le t
        have e : extendWork (walk le t) s 0 0 ≤ 24*sq B :=
          close_bound m (by rw [span]; omega)
        exact ⟨⟨bt,by omega⟩,by omega⟩

end WalkMeter

open WalkMeter

def batchWork (le : Oracle) (s : Tree) :=
  let t := binarize s
  mass t + visit le t + pending (walk le t)

variable {s : Tree} {le : Oracle} {w : Weight}

theorem batchWork_spec (nd : (ids s).Nodup) (r : Represents (ids s) le w)
    (inj : injective w) (big : block < n s) :
    bounded le (binarize s) ∧ (labels (walk le (binarize s)).path).length ≤ block ∧
    batchWork le s ≤ 10000000 * (mass s + 1)^3 := by
  obtain ⟨bin,e,_⟩ := binarize_spec s
  have d : (ids (binarize s)).Nodup := by rwa [e]
  have rep : Represents (ids (binarize s)) le w := by rwa [e]
  have b : block < n (binarize s) := by simpa [n,e] using big
  have m := binarize_mass s
  let B := 8*mass s
  have h : 2*mass (binarize s) ≤ B := by unfold B; omega
  obtain ⟨ok,v⟩ := visit_bound bin d rep inj b h
  obtain ⟨_,l,c⟩ := limits bin d rep inj b h
  refine ⟨ok,l,?_⟩
  have q : B+1 ≤ sq B := large
  have u : sq B ≤ 8*(mass s+1)*(8*(mass s+1)) :=
    Nat.mul_le_mul (by unfold B; omega) (by unfold B; omega)
  rw [Nat.mul_mul_mul_comm,←Nat.pow_two (mass s+1)] at u
  have v' : visit le (binarize s) ≤ 4*(mass s+1) * (4096*(mass s+1)^2) :=
    Nat.le_trans v (Nat.mul_le_mul (by omega) (by omega))
  rw [Nat.mul_mul_mul_comm,Nat.mul_comm (mass s+1),←Nat.pow_succ,show Nat.succ 2 = 3 by rfl] at v'
  have z : (mass s+1)^2 ≤ (mass s+1)^3 := Nat.pow_le_pow_right (by omega) (by omega)
  dsimp only [batchWork]
  omega

theorem batchWork_bound (nd : (ids s).Nodup) (r : Represents (ids s) le w)
    (inj : injective w) (big : block < n s) :
    batchWork le s ≤ 10000000 * (mass s + 1)^3 :=
  (batchWork_spec nd r inj big).2.2

end LinearMatroid.Two.Direct
