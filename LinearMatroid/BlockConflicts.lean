import LinearMatroid.ConflictPacking

/-! Unordered sample blocks. Backward two-exchange paths and
representatives in the diagonal slices together span the sampled rows. -/
namespace LinearMatroid.BlockConflicts
open Runnable Runnable.ExchangeCuts ConflictPacking
variable {r : List Nat → Nat} {C E X W : List Nat}

def path (r : List Nat → Nat) (C E X W : List Nat) (y w z : Nat) :=
  Exchange r C E X y w ∧ Exchange r C E W w z

def strict (r : List Nat → Nat) (C E X W T : List Nat) (b : Nat → Nat) (w : Nat) :=
  ∃ y ∈ T, ∃ z ∈ T, path r C E X W y w z ∧ b z < b y

def base (X T C : List Nat) := X.filter (fun x => !T.contains x) ++ C

def earlier (T : List Nat) (b : Nat → Nat) (i : Nat) :=
  T.filter (fun x => decide (b x < i))

theorem span (law : Lawful r) (bx : Basis r C E X) (bw : Basis r C E W)
    (dis : ∀ x ∈ X, x ∉ W) (T K U : List Nat) (b : Nat → Nat)
    (sub : T ⊆ X)
    (cross : ∀ w, strict r C E X W T b w → w ∈ K)
    (diag : ∀ y ∈ T, ∀ z ∈ T, ∀ w, path r C E X W y w z → b y = b z →
      ¬ strict r C E X W T b w →
      let D := earlier T b (b z) ++ (U ++ base X T C)
      r (w :: D) ≤ r D) :
    r (X ++ C) ≤ r (K ++ (U ++ base X T C)) := by
  let A := K ++ (U ++ base X T C)
  have ca : C ⊆ A := by intro z; simp [A,base]; grind
  have outside (i) (h : i ∈ X) (g : r A < r (i :: A)) : i ∈ T := by
    apply Classical.byContradiction
    intro no
    have m : i ∈ A := by simp [A,base,no,h]
    have := law.ext (i :: A) A (by simp; grind)
    omega
  have closed (n : Nat) : ∀ z ∈ T, b z = n → r (z :: A) ≤ r A := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro z hz eq
      apply Nat.le_of_not_gt
      intro g
      obtain ⟨w,e,gw⟩ := partner law bw A ca z (bx.1 (sub hz)) (dis _ (sub hz)) g
      obtain ⟨y,f,gy⟩ := partner law bx A ca w (bw.1 e.1) (fun t => dis w t e.1) gw
      have hy := outside y f.1 gy
      have no : ¬ strict r C E X W T b w := by
        intro h
        have m : w ∈ A := by simp [A,cross w h]
        have := law.ext (w :: A) A (by simp; grind)
        omega
      have same : b y = b z := by
        rcases Nat.lt_trichotomy (b y) (b z) with l|a|l
        · exact False.elim (Nat.not_lt_of_ge (ih (b y) (by omega) y hy rfl) gy)
        · exact a
        · exact False.elim (no ⟨y,hy,z,hz,⟨f,e⟩,l⟩)
      let P := earlier T b (b z)
      have flat := spanAll law P A (by
        intro x hx
        simp [P,earlier] at hx
        exact ih (b x) (by omega) x hx.1 rfl)
      have d := diag y hy z hz w ⟨f,e⟩ same no
      change r (w :: (P ++ (U ++ base X T C))) ≤ r (P ++ (U ++ base X T C)) at d
      have dr := law.diminish w (P ++ (U ++ base X T C)) (P ++ A) (by simp [A]; grind)
      have m := mono law (A := w :: A) (B := w :: (P ++ A)) (by simp)
      omega
  have h := spanAll law T A (fun x m => closed (b x) x m rfl)
  have k := mono law (A := X ++ C) (B := T ++ A) (by intro z; simp [A,base]; grind)
  exact h ▸ k

theorem budget (law : Lawful r) (bx : Basis r C E X)
    (T K U : List Nat) (sub : T ⊆ X) (nd : T.Nodup)
    (h : r (X ++ C) ≤ r (K ++ (U ++ base X T C))) :
    T.length ≤ K.length + U.length := by
  let p := fun x => T.contains x
  have perm := (List.filter_append_perm p X).length_eq
  rw [List.length_append] at perm
  have mem : T ⊆ X.filter p := by intro z; simp [p]; grind
  have := nd.length_le_of_subset mem
  have h1 := addBound law K (U ++ base X T C)
  have h2 := addBound law U (base X T C)
  have h3 := addBound law (X.filter (fun x => !p x)) C
  rw [bx.2.2.1] at h
  unfold base at *
  unfold p at *
  omega

end LinearMatroid.BlockConflicts
