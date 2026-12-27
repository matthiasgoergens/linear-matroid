import LinearMatroid.SwingSample
import LinearMatroid.PermCount

/-! Backwards exponential moment of insertion distances, allowing the
set of retained labels to be chosen after seeing the permutation. -/
namespace LinearMatroid.SwingInsert
open PermCount InversionMatch
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
/-- An arbitrary block with no available local rule on any member
has to be switchable. The same holds for the uncovered subset. -/
theorem uncovered (M : Rank α) (p : α → α → Prop) (V U : List α)
    (nd : U.Nodup) (sub : U ⊆ V)
    (miss : ∀ T : List α, T ⊆ V → ∀ x ∈ U, x ∈ T →
      ¬ (Swing.FirstRule M p (fun y => y ∈ T) x ∨ Swing.LastRule M p (fun y => y ∈ T) x)) :
    let T := fun y => y ∈ U
    (∀ x y, T x → T y → ¬ p x y) ∧
      M.r (Swing.attach (Swing.before p T) U) = M.r (Swing.before p T) + U.length ∧
      M.r (Swing.attach (Swing.late p T) U) = M.r (Swing.late p T) := by
  apply Classical.byContradiction
  intro h
  obtain ⟨x,hx,f⟩ := Swing.ruleExists M p U nd h
  exact miss U sub x hx hx f

omit [DecidableEq α] in
theorem sum_le (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y m => h y (by simp [m])))

omit [DecidableEq α] in
theorem scale (xs : List α) (f : α → Nat) (b : Nat) :
    (xs.map fun x => f x * b).sum = (xs.map f).sum*b := by
  induction xs <;> simp_all [Nat.add_mul]

/-- Weight of all deletion sequences of length j, with a multiplier
for each deleted label depending on the current set. -/
def mass (w : List α → α → Nat) : Nat → List α → Nat
  | 0, _ => 1
  | j+1, xs => (xs.map fun x => w xs x * mass w j (xs.erase x)).sum

theorem moment (w : List α → α → Nat) (B : Nat) (V : List α)
    (avg : ∀ xs : List α, xs ⊆ V → xs.Nodup → (xs.map (w xs)).sum ≤ B*xs.length)
    (j : Nat) (xs : List α) (s : xs ⊆ V) (nd : xs.Nodup) (l : xs.length = j) :
    mass w j xs ≤ B^j * fact j := by
  induction j generalizing xs with
  | zero => simp [mass,fact]
  | succ j ih =>
    rw [mass]
    refine Nat.le_trans (sum_le xs _ (fun x => w xs x * (B^j * fact j)) ?_) ?_
    · intro x h
      apply Nat.mul_le_mul_left
      exact ih _ (fun _ a => s (List.erase_subset a)) (nd.erase _)
        (by rw [List.length_erase_of_mem h,l]; omega)
    · rw [scale]
      refine Nat.le_trans (Nat.mul_le_mul_right _ (avg xs s nd)) ?_
      rw [l,Nat.pow_succ,fact]
      exact Nat.le_of_eq (by ac_rfl)

/-- Sum over all hindsight masks before dividing by the number
of permutations. No independence between mask and order. -/
theorem masks {β : Type} (events : List β) (m : β → Nat) (B n : Nat)
    (count : events.length ≤ 2^n) (each : ∀ b ∈ events, m b ≤ B^n * fact n) :
    (events.map m).sum ≤ (2*B)^n * fact n := by
  have h := sum_le events m (fun _ => B^n * fact n) each
  rw [List.map_const',List.sum_replicate_nat] at h
  rw [Nat.mul_pow,Nat.mul_assoc]
  exact Nat.le_trans h (Nat.mul_le_mul_right _ count)

/-- Truncated dyadic tails. The weighted number of labels at level j
is at most a geometric series with ratio one half. -/
theorem series (a : Nat → Nat) (M : Nat)
    (h : ∀ i, 2^i * a i ≤ M) (k : Nat) :
    (List.range k |>.map a).sum + 2 * a k ≤ 2*M := by
  suffices ∀ b : Nat → Nat, ∀ m, (∀ i, 2^i * b i ≤ m) →
      ((List.range k).map b).sum + 2*b k ≤ 2*m by exact this a M h
  clear h a M
  induction k with
  | zero => intro b m h; simpa using Nat.mul_le_mul_left 2 (h 0)
  | succ k ih =>
    intro b m h
    have t := ih (fun i => b (i+1)*2) m (by
      intro i
      simpa only [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm 2] using h (i+1))
    rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    change ((List.range k).map fun i => b (i+1)*2).sum + 2*(b (k+1)*2) ≤ 2*m at t
    rw [scale] at t
    have z : b 0 ≤ m := by simpa using h 0
    simp only [Function.comp_def,Nat.succ_eq_add_one]
    omega

/-- An insertion splits a live gap. Other live labels can disappear
when an extra rule becomes available. -/
theorem splitDrop (l r a b B : Nat) (ha : a ≤ l) (hb : b ≤ r) (hz : 4*B ≤ l+1+r) :
    (a-B) + (b-B) + min B (min l r) ≤ (l+1+r)-B := by
  omega

theorem central (B z : Nat) (h : 4*B ≤ z) : z ≤ 2*(z-B-B) := by omega

/-- Scale the total count of bad next arrivals to the population
at a uniformly chosen stopping time. F and G are counts summed
over permutations, P is the number of permutations. -/
theorem omissions (F G P m T h B : Nat) (far : 8*F ≤ T*P)
    (crowd : B*G ≤ 2*m*P) (size : m ≤ T*h)
    (cutoff : 16*h ≤ B) (pos : 0 < h) :
    4*(F+G) ≤ T*P := by
  have t : h*(8*G) ≤ h*(T*P) := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    have a := Nat.mul_le_mul_right G cutoff
    have b := Nat.mul_le_mul_right P (Nat.mul_le_mul_left 2 size)
    exact Nat.le_trans (Nat.le_of_eq (by rw [show (16 : Nat) = 2*8 by decide]; ac_rfl : 2*(h*(8*G)) = 16*h*G))
      (Nat.le_trans a (Nat.le_trans crowd (Nat.le_trans b (Nat.le_of_eq (by ac_rfl)))))
  have := Nat.le_of_mul_le_mul_left t pos
  omega

end LinearMatroid.SwingInsert
