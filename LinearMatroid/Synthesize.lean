import LinearMatroid.Decision

/-! Executable finite synthesis of comparison trees. The search runs before
the input weights are supplied. Only questions splitting the current
list of possible inputs are worth trying. -/
namespace LinearMatroid.Synthesize
open Offline Decision

abbrev Goal := Weight → Test

def Fits (xs : IDs) (f : Goal) (ws : List Weight) (c : Code) :=
  ∀ w ∈ ws, ∀ x ∈ xs, execute w c x = f w x

def pairs (xs : IDs) := xs.flatMap fun x => xs.map fun y => (x,y)

@[simp] theorem pair_mem {xs : IDs} {x y : Nat} :
    (x,y) ∈ pairs xs ↔ x ∈ xs ∧ y ∈ xs := by simp [pairs]

def part (ws : List Weight) (x y : Nat) (b : Bool) :=
  ws.filter fun w => decide (w x ≤ w y) == b

def tryPair (rec : List Weight → Option Code) (ws : List Weight) (p : Nat × Nat) :
    Option Code :=
  let a := part ws p.1 p.2 true
  let b := part ws p.1 p.2 false
  if a.isEmpty || b.isEmpty then none else do
    let l ← rec a
    let r ← rec b
    return .ask p.1 p.2 l r

def guess (f : Goal) (ws : List Weight) : Test :=
  match ws with
  | [] => fun _ => false
  | w::_ => f w

def agrees (xs : IDs) (f : Goal) (ws : List Weight) :=
  ws.all fun w => xs.all fun x => guess f ws x == f w x

def search (xs : IDs) (f : Goal) : Nat → List Weight → Option Code
  | d, ws =>
    if agrees xs f ws then some (.answer (guess f ws)) else
      match d with
      | 0 => none
      | n+1 => (pairs xs).findSome? (tryPair (search xs f n) ws)

variable {xs : IDs} {f : Goal} {d : Nat} {ws : List Weight} {c : Code}

theorem sound (h : search xs f d ws = some c) :
    localTo xs c ∧ depth c ≤ d ∧ Fits xs f ws c := by
  induction d generalizing ws c with
  | zero =>
    rw [search] at h
    split at h
    · rename_i e
      cases h
      simpa [localTo,depth,Fits,execute,agrees] using e
    · contradiction
  | succ d ih =>
    rw [search] at h
    split at h
    · rename_i e
      cases h
      simpa [localTo,depth,Fits,execute,agrees] using e
    · obtain ⟨u,⟨x,y⟩,v,eq,hp,_⟩ := List.findSome?_eq_some_iff.mp h
      have mem : (x,y) ∈ pairs xs := by rw [eq]; simp
      obtain ⟨hx,hy⟩ := pair_mem.mp mem
      simp only [tryPair] at hp
      split at hp
      · contradiction
      cases l : search xs f d (part ws x y true) <;>
        cases r : search xs f d (part ws x y false) <;> simp [l,r] at hp
      subst c
      obtain ⟨ml,dl,fl⟩ := ih l
      obtain ⟨mr,dr,fr⟩ := ih r
      refine ⟨⟨hx,hy,ml,mr⟩,by simp [depth]; omega,?_⟩
      intro w hw z hz
      rw [execute]
      split
      · exact fl w (by simp [part,hw]; omega) z hz
      · exact fr w (by simp [part,hw]; omega) z hz

theorem complete (loc : localTo xs c) (cost : depth c ≤ d) (fit : Fits xs f ws c) :
    search xs f d ws ≠ none := by
  induction c generalizing d ws with
  | answer a =>
    have ok : agrees xs f ws = true := by
      simp only [agrees,List.all_eq_true,beq_iff_eq]
      intro w hw x hx
      cases ws with
      | nil => contradiction
      | cons v vs => exact (fit v (by simp) x hx).symm.trans (fit w hw x hx)
    cases d <;> simp [search,ok]
  | ask x y l r il ir =>
    obtain ⟨hx,hy,ml,mr⟩ := loc
    simp only [depth] at cost
    by_cases a : (part ws x y true).isEmpty = true
    · apply ir mr (by omega)
      intro w hw z hz
      have hn : ¬ w x ≤ w y := by
        intro h
        have : w ∈ part ws x y true := by simp [part,hw,h]
        rw [List.isEmpty_iff.mp a] at this; contradiction
      simpa [execute,hn] using fit w hw z hz
    by_cases b : (part ws x y false).isEmpty = true
    · apply il ml (by omega)
      intro w hw z hz
      have hn : w x ≤ w y := by
        apply Nat.le_of_not_gt; intro h
        have : w ∈ part ws x y false := by simp [part,hw,Nat.not_le.mpr h]
        rw [List.isEmpty_iff.mp b] at this; contradiction
      simpa [execute,hn] using fit w hw z hz
    cases d with
    | zero => omega
    | succ d =>
      have hl := il (ws:=part ws x y true) (d:=d) ml (by omega) (by
        intro w hw z hz
        simp [part] at hw
        simpa [execute,hw.2] using fit w hw.1 z hz)
      have hr := ir (ws:=part ws x y false) (d:=d) mr (by omega) (by
        intro w hw z hz
        simp [part] at hw
        simpa [execute,Nat.not_le.mpr hw.2] using fit w hw.1 z hz)
      rw [search]
      split
      · simp
      intro hn
      have no := List.findSome?_eq_none_iff.mp hn (x,y) (pair_mem.mpr ⟨hx,hy⟩)
      cases el : search xs f d (part ws x y true) <;>
        cases er : search xs f d (part ws x y false) <;>
        simp [tryPair,a,b,el,er] at no hl hr

end LinearMatroid.Synthesize
