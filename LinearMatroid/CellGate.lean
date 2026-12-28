import LinearMatroid.GateTail
import LinearMatroid.ChainProbe

/-! The contents of a cell can differ by claim. A first failure activates
the cell. From then on only certified uses of that cell are allowed. -/
namespace LinearMatroid.CellGate
open Classical
noncomputable section
variable {C I : Type}

/-- A trace for a single target, with the probing policy abstracted out.
The continuation menu may depend on probes for other targets too. -/
structure Rules (C I : Type) where
  pass : C → Prop
  failed : C → List I

namespace Rules
variable (r : Rules C I)

def good (c : C) := r.pass c ∧ r.failed c = []

inductive Run : Nat → List C → Bool → List C → List C → Prop
  | timeout (s) : Run 0 s true [] []
  | reject (t s) (h : ∀ c ∈ s, ¬ r.pass c) : Run (t+1) s false [] []
  | accept (t s c) (v : c ∈ s) (ok : r.good c) : Run (t+1) s true [] []
  | step {t s u c a l lost}
      (v : c ∈ s) (p : r.pass c) (f : r.failed c ≠ [])
      (sub : u ⊆ s)
      (safe : ∀ e ∈ u, ∀ i ∈ r.failed c, i ∉ r.failed e)
      (rest : Run t u a l lost) :
      Run (t+1) s a (c::l) ((s.filter fun e => decide (e ∉ u)) ++ lost)

/-- Any dropped witness used an uncertified option at an activation.
The list 'lost' logs the claims removed by these probes. -/
theorem missed {t s l lost} (h : r.Run t s false l lost) (c : C)
    (v : c ∈ s) (ok : r.good c) : c ∈ lost := by
  generalize he : false = a at h
  induction h with
  | timeout => contradiction
  | accept => contradiction
  | reject _ _ fail => exact (fail c v ok.1).elim
  | @step _ _ u _ _ _ _ _ _ _ _ _ _ ih =>
    by_cases m : c ∈ u
    · exact List.mem_append_right _ (ih m he)
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨v,decide_eq_true m⟩)

theorem trials {t s a l lost} (h : r.Run t s a l lost)
    (none : ∀ c ∈ s, ¬ r.good c) :
    l ⊆ s ∧ (a = true → l.length = t) ∧
    l.Pairwise (fun c e => ∀ i ∈ r.failed c, i ∉ r.failed e) ∧
    ∀ c ∈ l, r.pass c ∧ r.failed c ≠ [] := by
  induction h with
  | timeout => simp
  | reject => simp
  | accept _ _ c v ok => exact (none c v ok).elim
  | step v p f sub safe _ ih =>
    obtain ⟨incl,len,disj,valid⟩ := ih (fun c m => none c (sub m))
    refine ⟨List.cons_subset.mpr ⟨v,fun _ m => sub (incl m)⟩,
      fun e => by simp [len e],List.pairwise_cons.mpr ⟨fun c m => safe c (incl m),disj⟩,?_⟩
    intro c m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨p,f⟩
    · exact valid c m
end Rules
end
end LinearMatroid.CellGate

namespace LinearMatroid.CellGate

/-- A passing forecast beyond the certified prefix can be flipped by
the lower endpoint of the remaining interval of possible slots. -/
theorem shortfall {lo p k : Nat} (pass : k ≤ p) (miss : ¬ k ≤ lo) :
    ChainProbe.flip p lo k := fun e => miss (e.mp pass)

/-- Charge omissions to distinct activated rows for the true record.
The comparison trace may include rows for arbitrarily many other targets. -/
theorem omissions {A X : Type} [DecidableEq A] {b m d h : Nat} {a : A}
    {xs zs : List A} (tr : ChainProbe.Trace b a xs m d zs)
    (mem : a ∈ xs) (menu : xs.length ≤ 2^h)
    (missed : List X) (row : X → Nat) (flips : List Nat)
    (size : flips.length = d) (unique : (missed.map row).Nodup)
    (charge : ∀ x ∈ missed, row x ∈ flips) :
    b * missed.length ≤ m + h := by
  have u : missed.map row ⊆ flips := by
    intro i hi
    obtain ⟨x,v,rfl⟩ := List.mem_map.mp hi
    exact charge x v
  have len := List.Nodup.length_le_of_subset unique u
  rw [List.length_map,size] at len
  exact Nat.le_trans (Nat.mul_le_mul_left _ len) (ChainProbe.errors tr mem menu)

end LinearMatroid.CellGate
