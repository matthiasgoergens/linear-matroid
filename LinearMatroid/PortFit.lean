import LinearMatroid.GapComponents
import LinearMatroid.RankColours

/-! Fitting nested path prefixes to one reference basis. See PORT_FIT.md. -/
namespace LinearMatroid.PortFit
variable {α : Type} (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
include full

theorem interpolate {A C : Mask α} {k : Nat} (ac : Sub A C)
    (lo : M.r A ≤ k) (hi : k ≤ M.r C) :
    ∃ Q, Sub A Q ∧ Sub Q C ∧ M.r Q = k := by
  suffices ∀ m : Nat, ∀ U, Sub U C → M.r U ≤ k → k ≤ M.r U + m →
      ∃ Q, Sub U Q ∧ Sub Q C ∧ M.r Q = k from this k A ac lo (by omega)
  intro m
  induction m with
  | zero =>
    intro U sub le ge
    exact ⟨U,fun _ => id,sub,by omega⟩
  | succ m ih =>
    intro U sub le ge
    by_cases eq : M.r U = k
    · exact ⟨U,fun _ => id,sub,eq⟩
    obtain ⟨x,xc,g⟩ := GapComponents.augment M xs full sub (by omega)
    have a : Sub (add x U) C := by
      rintro y (rfl | h)
      · exact xc
      · exact sub _ h
    have := M.step x U
    obtain ⟨Q,l,h,r⟩ := ih (add x U) a (by omega) (by omega)
    exact ⟨Q,fun y u => l y (.inr u),h,r⟩

/-- P is the mandatory part and A is the largest permitted set. In the
saturated case taking all A preserves room for the preceding stage. -/
def Fit (M : Rank α) (P A Q : Mask α) (k : Nat) :=
  Sub P Q ∧ Sub Q A ∧ M.r Q = min k (M.r A) ∧ (M.r A ≤ k → Q = A)

theorem backward {P A P' Q' : Mask α} (b : α) (k : Nat)
    (pa : Sub P A) (pp : Sub P P') (small : M.r P ≤ k)
    (later : Fit M P' (add b A) Q' (k+1)) :
    ∃ Q, Fit M P A Q k ∧ Sub Q Q' := by
  obtain ⟨p',q',eq,sat⟩ := later
  by_cases low : M.r A ≤ k
  · have := M.step b A
    have e := sat (by omega)
    exact ⟨A,⟨pa,fun _ => id,by omega,fun _ => rfl⟩,
      by rw [e]; exact fun _ h => .inr h⟩
  let C : Mask α := fun x => Q' x ∧ A x
  have pc : Sub P C := fun x h => ⟨p' x (pp x h),pa x h⟩
  have sub : Sub Q' (add b C) := by
    intro x h
    exact (q' x h).imp_right fun a => ⟨h,a⟩
  have le := RankColours.monotone M xs full sub
  have step := M.step b C
  have up := M.step b A
  obtain ⟨Q,l,h,r⟩ := interpolate M xs full pc small (by omega)
  exact ⟨Q,⟨l,fun x u => (h x u).2,by omega,fun z => (low z).elim⟩,
    fun x u => (h x u).1⟩

/-- Build all prefixes at once. Indices count reference elements. -/
theorem chain (P A : Nat → Mask α) (b : Nat → α) (d n : Nat)
    (allowed : ∀ i, i ≤ n → Sub (P i) (A i))
    (nested : ∀ i, i < n → Sub (P i) (P (i+1)))
    (step : ∀ i, i < n → A (i+1) = add (b i) (A i))
    (peak : ∀ i, i ≤ n → M.r (P i) ≤ i+d)
    (last : M.r (A n) ≤ n+d) :
    ∃ Q : Nat → Mask α, (∀ i, i ≤ n → Fit M (P i) (A i) (Q i) (i+d)) ∧
      ∀ i, i < n → Sub (Q i) (Q (i+1)) := by
  suffices ∀ h j : Nat, h+j = n → ∃ Q : Nat → Mask α,
      (∀ i, j ≤ i → i ≤ n → Fit M (P i) (A i) (Q i) (i+d)) ∧
      ∀ i, j ≤ i → i < n → Sub (Q i) (Q (i+1)) by
    obtain ⟨Q,f,s⟩ := this n 0 (by omega)
    exact ⟨Q,fun i => f i (Nat.zero_le _),fun i => s i (Nat.zero_le _)⟩
  intro h
  induction h with
  | zero =>
    intro j e
    refine ⟨A,?_,fun i a t => by omega⟩
    intro i a t
    have : i = n := by omega
    subst i
    exact ⟨allowed _ t,fun _ => id,by omega,fun _ => rfl⟩
  | succ h ih =>
    intro j e
    obtain ⟨Q,f,s⟩ := ih (j+1) (by omega)
    have g := f (j+1) (by omega) (by omega)
    rw [step j (by omega), show j+1+d = j+d+1 by omega] at g
    obtain ⟨q,fit,sub⟩ := backward M xs full (b j) (j+d)
      (allowed j (by omega)) (nested j (by omega)) (peak j (by omega)) g
    refine ⟨fun i => if i = j then q else Q i,?_,?_⟩
    · intro i a t
      dsimp only
      split
      · subst i; exact fit
      · exact f i (by omega) t
    · intro i a t
      dsimp only
      rw [ite_eq_right (show i+1 ≠ j by omega)]
      split
      · subst i; exact sub
      · exact s i (by omega) t
end LinearMatroid.PortFit
