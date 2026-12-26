import Std

/-! Largest interval first. The stamp is the length at which a label
was peeled. Comparability is required as far as the smaller stamp. -/
namespace LinearMatroid.LocalPeel

def Near (s a b : Nat) : Prop := a < b+s ∧ b < a+s

theorem pad {l s a b : Nat} (left : l ≤ a) (right : a < l+s)
    (near : Near s a b) : l-s ≤ b ∧ b < l+2*s := by
  unfold Near at near
  omega

theorem chunk {l s a b : Nat} (x : l ≤ a ∧ a < l+s) (y : l ≤ b ∧ b < l+s) :
    Near s a b := by unfold Near; omega

variable {α : Type} (pos : α → Nat) (P : α → α → Prop)

def Ready (stamp : α → Nat) :=
  ∀ x y, Near (stamp x) (pos x) (pos y) → Near (stamp y) (pos x) (pos y) →
    P x y ∨ P y x

/-- Each of three consecutive chunks already has all old labels
comparable before inserting the new list. -/
theorem oldChain (stamp : α → Nat) (old : Ready pos P stamp)
    (s l : Nat) (x y : α) (hx : l ≤ pos x ∧ pos x < l+s)
    (hy : l ≤ pos y ∧ pos y < l+s) (u : s ≤ stamp x) (v : s ≤ stamp y) :
    P x y ∨ P y x := by
  have h := chunk hx hy
  unfold Near at h
  apply old <;> unfold Near <;> omega

def update (stamp : α → Nat) (fresh : α → Bool) (s : Nat) :=
  fun x => if fresh x then s else stamp x

/-- One merge extends the invariant. Zero stamps make the antecedent
false, including at the uninitialised labels. -/
theorem extend (stamp : α → Nat) (old : Ready pos P stamp)
    (fresh : α → Bool) (s l : Nat)
    (inside : ∀ a, fresh a → l ≤ pos a ∧ pos a < l+s)
    (Q : α → α → Prop) (keep : ∀ a b, P a b → Q a b)
    (merge : ∀ a b, fresh a → 0 < update stamp fresh s b →
      l-s ≤ pos b ∧ pos b < l+2*s → Q a b ∨ Q b a) :
    Ready pos Q (update stamp fresh s) := by
  intro a b ha hb
  by_cases x : fresh a
  · rw [update,ite_eq_left x] at ha
    exact merge a b x (by unfold Near at hb; omega)
      (pad (inside _ x).1 (inside _ x).2 ha)
  by_cases y : fresh b
  · rw [update,ite_eq_left y] at hb
    exact (merge b a y (by unfold Near at ha; omega)
      (pad (inside _ y).1 (inside _ y).2 ⟨hb.2,hb.1⟩)).symm
  rw [update,ite_eq_right x] at ha
  rw [update,ite_eq_right y] at hb
  exact (old a b ha hb).imp (keep a b) (keep b a)

/-- The padded lengths are charged to disjoint newly peeled chains. -/
theorem budget (d : Nat) (jobs : List (Nat × Nat))
    (dense : ∀ j ∈ jobs, j.1 ≤ d * j.2) :
    (jobs.map (fun j => 3*j.1)).sum ≤ 3*d*(jobs.map Prod.snd).sum := by
  induction jobs with
  | nil => simp
  | cons j jobs ih =>
    specialize ih (fun i m => dense i (.tail _ m))
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (dense j (.head _))) ih

end LinearMatroid.LocalPeel
