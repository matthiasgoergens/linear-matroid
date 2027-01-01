import Std

/-! Fractional release covers. Clear denominators by repeating group
indices. A group pays one delay for a nominee represented elsewhere. -/
namespace LinearMatroid.NominationTail
open Classical
noncomputable section
variable {α β : Type}

def mass (xs : List α) (f : α → Nat) := (xs.map f).sum

theorem plus (xs : List α) (f g : α → Nat) :
    mass xs (fun x => f x + g x) = mass xs f + mass xs g := by
  unfold mass
  induction xs <;> simp_all <;> omega

theorem le (xs : List α) (f g : α → Nat) (h : ∀ x, f x ≤ g x) :
    mass xs f ≤ mass xs g := by
  unfold mass
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x) ih

def bit (p : Prop) : Nat := if p then 1 else 0

theorem swap (gs : List α) (ys : List β) (r : α → β → Prop) :
    mass gs (fun i => mass ys (fun y => bit (r i y))) =
    mass ys (fun y => mass gs (fun i => bit (r i y))) := by
  induction gs with
  | nil =>
    have zero (l : List β) : mass l (fun _ => 0) = 0 := by
      induction l <;> simp_all [mass]
    exact (zero ys).symm
  | cons i gs ih =>
    change mass ys (fun y => bit (r i y)) + mass gs _ =
      mass ys (fun y => bit (r i y) + mass gs (fun j => bit (r j y)))
    rw [plus,ih]

def load (gs : List α) (F : α → β → Prop) (y : β) :=
  mass gs (fun i => bit (F i y))

/-- Nominees in a group may outnumber representatives released in it.
Every nominee occurs in at least d groups, via its representative.
The total excess is paid by deficits on unreleased nonnominees. -/
theorem bill (gs : List α) (ys : List β) (d : Nat)
    (orig now nom : α → β → Prop) (chosen : β → Prop)
    (wins : ∀ i y, nom i y → chosen y ∧ now i y)
    (persist : ∀ i y, orig i y → now i y)
    (balanced : mass ys (load gs now) = mass ys (fun _ => d))
    (drops : α → Nat)
    (reps : mass gs drops = mass ys (fun y => if chosen y then d else 0)) :
    mass gs (fun i => mass ys (fun y => bit (nom i y))) ≤
    mass gs drops + mass ys (fun y => d - load gs orig y) := by
  change mass gs (fun i => mass ys (fun y => bit (nom i y))) ≤ _
  rw [swap,reps]
  have aux := le ys
    (fun y => load gs nom y + d)
    (fun y => (if chosen y then d else 0) + (d - load gs orig y) + load gs now y) (by
      intro y
      have h : load gs nom y ≤ load gs now y :=
        le gs _ _ (by intro i; have := wins i y; unfold bit; grind)
      have p : load gs orig y ≤ load gs now y :=
        le gs _ _ (by intro i; have := persist i y; unfold bit; grind)
      split
      · omega
      next no =>
        have z : load gs nom y = 0 := by
          have eq : (fun i => bit (nom i y)) = (fun _ => 0) := by
            funext i; have := wins i y; unfold bit; grind
          unfold load
          rw [eq]
          have zero (l : List α) : mass l (fun _ => 0) = 0 := by
            induction l <;> simp_all [mass]
          exact zero gs
        omega)
  rw [plus,plus,plus,balanced] at aux
  change mass ys (load gs nom) ≤ _
  omega

/-- Work backwards from a deadline. The first round uses the full
number of distinct nominees, later rounds need only one per live group. -/
theorem tail (gs : List α) (p v drop : Nat → α → Nat) (e : Nat → Nat)
    (step : ∀ j i, p (j+1) i + drop j i = p j i)
    (inside : ∀ j i, drop j i ≤ v j i)
    (live : ∀ j i, 0 < p j i → 0 < v j i)
    (paid : ∀ j, mass gs (v j) ≤ mass gs (drop j) + e j)
    (t : Nat) :
    mass gs (p (t+1)) ≤ mass gs (fun i => p 0 i - v 0 i - t) +
      mass (List.range (t+1)) e := by
  have sumStep (j k : Nat) (f : α → Nat)
      (each : ∀ i, p (j+1) i - k + drop j i ≤ f i + v j i) :
      mass gs (fun i => p (j+1) i - k) ≤ mass gs f + e j := by
    have h := le gs (fun i => p (j+1) i - k + drop j i)
      (fun i => f i + v j i) each
    rw [plus,plus] at h
    have := paid j
    omega
  have aux (j k : Nat) : mass gs (fun i => p (j+1) i - k) ≤
      mass gs (fun i => p 0 i - v 0 i - (j+k)) + mass (List.range (j+1)) e := by
    induction j generalizing k with
    | zero =>
      simp only [Nat.zero_add]
      have h := sumStep 0 k (fun i => p 0 i - v 0 i - k) (by
        intro i; have := step 0 i; have := inside 0 i; omega)
      simpa [mass,List.range_succ] using h
    | succ j ih =>
      have h := sumStep (j+1) k (fun i => p (j+1) i - (k+1)) (by
        intro i; have := step (j+1) i; have := inside (j+1) i
        have := live (j+1) i; omega)
      have eq : mass (List.range (j+1+1)) e = mass (List.range (j+1)) e + e (j+1) := by
        rw [List.range_succ]; simp [mass]
      rw [eq,show j+1+k = j+(k+1) by omega]
      specialize ih (k+1)
      omega
  simpa using aux t 0
end
end LinearMatroid.NominationTail
