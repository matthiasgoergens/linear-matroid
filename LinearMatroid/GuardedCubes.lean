import LinearMatroid.Freeze
import LinearMatroid.ChainClaims

/-! Loss of local ranks after moving guards and disjoint witness counts. -/
namespace LinearMatroid.GuardedCubes
open Classical ChainClaims
open Freeze (join dr)
noncomputable section
variable {α β : Type}

/-- If inserting extra earlier labels does not change the full block's
rank increment, it does not change any internal rank increment. -/
theorem preserve (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    {P Q A B : Mask α} (earlier : Sub P Q) (inside : Sub A B)
    (same : M.r (join P B) + M.r Q = M.r (join Q B) + M.r P) :
    M.r (join P A) + M.r Q = M.r (join Q A) + M.r P := by
  have l := dr M xs full earlier A
  have h := dr M xs full (show Sub (join P A) (join Q A) from
    fun y v => Or.imp (earlier y) id v) B
  have eq (X : Mask α) : join (join X A) B = join X B := by
    funext y
    apply propext
    exact ⟨fun e => e.elim (fun t => t.imp_right (inside y)) Or.inr,
      fun e => e.elim (fun t => Or.inl (Or.inl t)) Or.inr⟩
  rw [eq,eq] at h
  omega

/-- Common subsequence block ranks dominate both full-order increments.
A changed increment consumes a unit from one of the two deficits. -/
theorem damaged (l : List β) (common before after : β → Nat)
    (left : ∀ i ∈ l, before i ≤ common i)
    (right : ∀ i ∈ l, after i ≤ common i) :
    count l (fun i => before i ≠ common i ∨ after i ≠ common i) +
      (l.map before).sum + (l.map after).sum ≤ 2 * (l.map common).sum := by
  induction l with
  | nil => simp [count]
  | cons i l ih =>
    have a := left i (.head _)
    have b := right i (.head _)
    have c := ih (fun j m => left j (.tail _ m)) (fun j m => right j (.tail _ m))
    unfold count at *
    simp only [List.filter_cons,List.map_cons,List.sum_cons]
    split <;> simp_all <;> omega

theorem charge (bad shared original moved rank guards : Nat)
    (h : bad + original + moved ≤ 2 * shared)
    (upper : shared ≤ rank) (u : rank ≤ original + guards)
    (v : rank ≤ moved + guards) : bad ≤ 2 * guards := by omega

/-- Each directed comparison can stop one relocation, using its
dearer endpoint for a move to the front, cheaper for a move back. -/
theorem witnesses (moves : List α) (tests : List β) (blocks : β → α → Prop)
    (unique : ∀ b ∈ tests, count moves (blocks b) ≤ 1)
    (necessary : ∀ i ∈ moves, ∃ b ∈ tests, blocks b i) :
    moves.length ≤ tests.length := by
  by_cases h : 0 < moves.length
  · obtain ⟨b,m,e⟩ := heavy moves tests blocks necessary h
    exact Nat.le_trans e (by simpa using Nat.mul_le_mul_left tests.length (unique b m))
  omega

/-- With one special symbol among a+1 choices, count ordered strings
with zero, one and exactly two special positions. -/
theorem two (m a : Nat) :
    a^(m+2) + (m+2)*a^(m+1) + ((m+2)*(m+1)/2)*a^m ≤ (a+1)^(m+2) := by
  induction m with
  | zero => simp [Nat.pow_succ]; grind
  | succ m ih =>
    have e : (m+1+2)*(m+1+1)/2 = (m+2)*(m+1)/2 + (m+2) := by
      have : (m+1+2)*(m+1+1) = (m+2)*(m+1) + 2*(m+2) := by grind
      omega
    have h := Nat.mul_le_mul_right (a+1) ih
    rw [e,show m+1+2 = m+2+1 by omega,Nat.pow_succ (a+1) (m+2)]
    simp only [Nat.pow_succ] at h ⊢
    have z := Nat.zero_le ((m+2)*(m+1)/2*a^m)
    grind

end
end LinearMatroid.GuardedCubes
