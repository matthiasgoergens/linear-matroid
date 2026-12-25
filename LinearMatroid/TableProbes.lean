import LinearMatroid.TableSampleRank

/-! End-of-chunk probes. The order of states is inclusion of bit masks. -/
namespace LinearMatroid.TableProbes
variable {α : Type}

def Le (a b : α → Prop) := ∀ i, a i → b i

/-- The greatest minimiser grows under a nonincreasing perturbation. -/
theorem grows (a b : α → Prop) (f g : (α → Prop) → Int)
    (sub : f (fun i => a i ∧ b i) + f (fun i => a i ∨ b i) ≤ f a + f b)
    (old : ∀ z, f a ≤ f z)
    (greatest : ∀ z, g z ≤ g b → Le z b)
    (dec : ∀ u v, Le u v → g v - f v ≤ g u - f u) : Le a b := by
  let u := fun i => a i ∨ b i
  have h := dec b u (fun _ => Or.inr)
  have t := old (fun i => a i ∧ b i)
  have h' : g u ≤ g b := by unfold u at *; omega
  exact fun i hi => greatest u h' i (Or.inl hi)

/-- Different coordinates need not be read in the same state. -/
theorem sandwich (old later : α → Prop) (states : α → α → Prop)
    (lower : ∀ i, Le old (states i))
    (upper : ∀ i, Le (states i) later) :
    Le old (fun i => states i i) ∧ Le (fun i => states i i) later :=
  ⟨fun i => lower i i, fun i => upper i i⟩

theorem safe (before last probe : α → Prop) (h : (α → Prop) → Nat)
    (mono : ∀ u v, Le u v → h v ≤ h u)
    (a : Le before last) (b : Le last probe) (win : h probe = 1) :
    1 ≤ h before := by
  have := mono before probe (fun i x => b i (a i x))
  omega

theorem pay (probe later : α → Prop) (h : (α → Prop) → Nat)
    (mono : ∀ u v, Le u v → h v ≤ h u)
    (le : Le probe later) (j : Nat) (win : 8*j ≤ h later) :
    8*j ≤ h probe := Nat.le_trans win (mono probe later le)

theorem reduce (n s r b marks probes fee : Nat)
    (orientation : n ≤ 2*r) (size : 8*s ≤ n+8*probes)
    (ends : r ≤ 8*b+16*fee) (cert : 8*b ≤ marks+8*probes)
    (valid : marks ≤ n) (budget : 32768*(9*probes+16*fee) ≤ 4096*n) :
    5*(s+(n-marks)) ≤ 4*n := by omega

end LinearMatroid.TableProbes
