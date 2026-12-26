import LinearMatroid.DotLayers

/-! A single chain of prefix sets can test many independent switches.
The contracted subsets of Z can vary from test to test. -/
namespace LinearMatroid.AdjacentBudget
open DotLayers Freeze
variable {α : Type} {M : Rank α} {Z : Mask α}

def up (M : Rank α) (S : Mask α) (x : α) := M.r S < M.r (add x S)

/-- The first fixing is sensitive to swapping x past y, the second
has an unchanged x bit. -/
structure Switch (M : Rank α) (Z S : Mask α) (x y : α) (A B : Mask α) : Prop where
  sa : Sub S A
  az : Sub A (join S Z)
  sb : Sub S B
  bz : Sub B (join S Z)
  on : up M A x
  off : ¬ up M (add y A) x
  fixed : up M B x ↔ up M (add y B) x

variable (xs : List α) (full : ∀ a, a ∈ xs)
include xs full

theorem spend {S A B : Mask α} {x y : α} (s : Switch M Z S x y A B) :
    gap M Z (add x (add y S)) < gap M Z S := by
  have a := anti (M := M) xs full Z (A := S) (B := add x S) (fun _ => Or.inr)
  have b := anti (M := M) xs full Z (A := add x S) (B := add x (add y S))
    (fun _ h => h.imp_right Or.inr)
  have c := anti (M := M) xs full Z (A := S) (B := add y S) (fun _ => Or.inr)
  have d := anti (M := M) xs full Z (A := add y S) (B := add x (add y S)) (fun _ => Or.inr)
  apply Nat.lt_of_not_ge
  intro ge
  have on := transfer (M := M) xs full Z S A B x s.sa s.az s.sb s.bz (by omega) s.on
  apply s.off
  apply transfer (M := M) xs full Z (add y S) (add y B) (add y A) x
    (fun t h => h.imp_right (s.sb t)) _ (fun t h => h.imp_right (s.sa t)) _ (by omega)
    (s.fixed.mp on)
  all_goals rw [show join (add y S) Z = add y (join S Z) by funext t; simp [join,add,or_assoc]]
  · exact fun t h => h.imp_right (s.bz t)
  · exact fun t h => h.imp_right (s.az t)

inductive Chain (M : Rank α) (Z : Mask α) : Mask α → Nat → Prop
  | done {S} (clean : ∀ x, S x → ¬ Z x) : Chain M Z S 0
  | step {S T A B x y n} (advance : Sub S T) (sw : Switch M Z T x y A B)
      (next : Chain M Z (add x (add y T)) n) : Chain M Z S (n+1)

theorem bill {S : Mask α} {n : Nat} (c : Chain M Z S n) :
    n + gap M Z (fun x => ¬ Z x) ≤ gap M Z S := by
  induction c with
  | done clean =>
    rw [Nat.zero_add]
    exact anti xs full Z clean
  | step advance sw _ ih =>
    have := spend xs full sw
    have := anti (M := M) xs full Z advance
    omega

theorem bound {n : Nat} (c : Chain M Z (fun _ => False) n) :
    n + M.r (fun _ => True) ≤ M.r Z + M.r (fun x => ¬ Z x) := by
  have h := bill xs full c
  unfold gap at h
  rw [show join (fun _ => False) Z = Z by funext x; simp [join], M.zero,
      show join (fun x => ¬ Z x) Z = (fun _ => True) by funext x; simp [join]; grind] at h
  omega

omit xs full in
/-- Opposed precedence chains force every common ordering to
contain at most one designated pair. -/
theorem obstruction (b y : Nat → Nat) (n : Nat)
    (p : ∀ i, i+1 < n → b i < b (i+1))
    (q : ∀ i, i+1 < n → y (i+1) < y i)
    {i j : Nat} (lt : i < j) (hj : j < n) : b i < b j ∧ y j < y i := by
  induction j with
  | zero => omega
  | succ j ih =>
    have a := p j hj
    have d := q j hj
    by_cases h : i = j
    · subst i; exact ⟨a,d⟩
    have := ih (by omega) (by omega)
    omega

end LinearMatroid.AdjacentBudget
