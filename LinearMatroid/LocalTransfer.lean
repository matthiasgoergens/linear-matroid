import LinearMatroid.SupportSweep
import LinearMatroid.CycleSweep

/-! A quotient can forget rank outside the current window. Within it,
equal marginal ranks on the rows transfer all tests on spanned labels. -/
namespace LinearMatroid.LocalTransfer
open Freeze HiddenFrame LocalOrder
variable {α : Type}

theorem covered (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (F V : Mask α) (span : ∀ y, V y → Sp M F y) :
    M.r (join F V) = M.r F := by
  have h := CycleSweep.spanned M F V xs (fun y _ => span y)
  rwa [show pool F V xs = join F V by funext y; simp [pool,seen,join,full]] at h

/-- All intermediate sets have the same defect when the endpoints do. -/
theorem interval (M N : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (quot : ∀ Y y, Sp M Y y → Sp N Y y)
    (C F P : Mask α) (sub : Sub C P) (within : Sub P F)
    (eq : M.r F + N.r C = M.r C + N.r F) :
    M.r P + N.r C = M.r C + N.r P := by
  have := monotone M N xs full quot sub
  have := monotone M N xs full quot within
  omega

/-- The context P can contain arbitrarily many nonrows. -/
theorem liftTest (M N : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (quot : ∀ Y y, Sp M Y y → Sp N Y y)
    (C F P : Mask α) (x : α) (sub : Sub C P)
    (eq : M.r F + N.r C = M.r C + N.r F)
    (span : ∀ y, add x P y → Sp M F y)
    (test : Sp N P x) : Sp M P x := by
  have m := covered M xs full F (add x P) span
  have n := covered N xs full F (add x P) (fun y h => quot _ _ (span y h))
  have e : M.r (join F (add x P)) + N.r C = M.r C + N.r (join F (add x P)) := by
    rw [m,n,eq]
  have := interval M N xs full quot C _ P sub (fun _ h => .inr (.inr h)) e
  have := interval M N xs full quot C _ (add x P) (fun _ h => .inr (sub _ h))
    (fun _ h => .inr h) e
  unfold Sp at *
  omega

/-- Same transfer for the quotient given by extending the certified
cheap context S to the actual cheap context L. -/
theorem reveal (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (S L F P : Mask α) (x : α) (sub : Sub S P)
    (eq : M.r (join F L) + M.r S = M.r F + M.r (join S L))
    (span : ∀ y, add x P y → Sp M F y)
    (test : Sp M (join P L) x) : Sp M P x := by
  let V := join F (add x P)
  have m : M.r V = M.r F := covered M xs full F (add x P) span
  have a := dr M xs full (A := S) (B := P) sub L
  have b := dr M xs full (A := add x P) (B := V) (fun _ h => .inr h) L
  have c := LaminarScreen.rankMono M xs full (U := join F L) (V := join V L)
    (fun _ h => h.imp_left Or.inl)
  rw [show join (add x P) L = add x (join P L) by funext y; simp [join,add,or_assoc]] at b
  unfold Sp at test ⊢
  omega

end LinearMatroid.LocalTransfer
