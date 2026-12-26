import LinearMatroid.LocalOrder
import LinearMatroid.Freeze

/-! A joint seed scan on two fixings of one matroid. Every step other
than a seed has a spanning witness on at least one side. -/
namespace LinearMatroid.SeedCharge
open Classical LocalOrder
noncomputable section
variable {α : Type} (M : Rank α) (F A B : Mask α)

def blocked (C : Mask α) (x : α) (t : List α) :=
  ∃ D, Sub D (pool C allItems t) ∧ M.r (add x D) ≤ M.r D

theorem charge (fa : Sub F A) (fb : Sub F B) (S : Mask α) (xs : List α)
    (step : ∀ x t, (∃ a, xs = a ++ x::t) →
      S x ∨ blocked M A x t ∨ blocked M B x t) :
    tally (pick M A allItems) xs + tally (pick M B allItems) xs ≤
      tally (pick M F allItems) xs + sizeOfMask S xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have prev := ih (fun z u ⟨a,e⟩ => step z u ⟨x::a,by simp [e]⟩)
    have inc {C : Mask α} (sub : Sub F C) (p : pick M C allItems x t) :
        pick M F allItems x t :=
      ⟨trivial,Rank.smaller (fun z h => h.imp_left (sub z)) p.2⟩
    have no {C : Mask α} (h : blocked M C x t) : ¬pick M C allItems x t := by
      obtain ⟨D,sub,span⟩ := h
      exact fun p => Nat.not_lt_of_ge span (Rank.smaller sub p.2)
    have a := inc fa
    have b := inc fb
    have c := @no A
    have d := @no B
    have h := step x t ⟨[],rfl⟩
    simp only [sizeOfMask,tally] at prev ⊢
    grind

theorem rankBound (fa : Sub F A) (fb : Sub F B) (S : Mask α) (xs : List α)
    (step : ∀ x t, (∃ a, xs = a ++ x::t) →
      S x ∨ blocked M A x t ∨ blocked M B x t) :
    M.r (pool A allItems xs) + M.r (pool B allItems xs) + M.r F ≤
      M.r A + M.r B + M.r (pool F allItems xs) + sizeOfMask S xs := by
  have := charge M F A B fa fb S xs step
  have a := total M A allItems xs
  have b := total M B allItems xs
  have f := total M F allItems xs
  omega

/-- Each nontrivial alternating cycle of length 2u costs one seed
and contains u ≥ 2 bad pairs. -/
theorem cycles (s good bad num d k : Nat)
    (pairs : s = good + bad) (large : 2*num ≤ bad)
    (bill : 2*s ≤ d + (good + num)) (removed : 2*d = 2*s + k) :
    bad ≤ k := by omega


open Freeze

/-- If a slice spends no rank on the fixing, all subranks agree. -/
theorem clean (univ : List α) (full : ∀ x, x ∈ univ)
    (fa : Sub F A) (U V : Mask α) (vu : Sub V U)
    (eq : M.r (join F U) + M.r A = M.r (join A U) + M.r F) :
    M.r (join F V) + M.r A = M.r (join A V) + M.r F := by
  have a := dr M univ full fa V
  have b := dr M univ full (A := join F V) (B := join A V)
    (fun x h => h.imp_left (fa x)) U
  have absorb (T : Mask α) : join (join T V) U = join T U := by
    funext x
    have := vu x
    simp only [join]
    grind
  rw [absorb,absorb] at b
  omega

/-- Count defects in an arbitrary ordered partition, using increments
of the common restriction and both fixed minors. -/
structure Slice where
  f : Nat
  a : Nat
  b : Nat
  fa : a ≤ f
  fb : b ≤ f

def debt (u : Slice) := 2*u.f - (u.a+u.b)
def dirty (u : Slice) := if u.a = u.f ∧ u.b = u.f then 0 else 1

theorem telescope (us : List Slice) :
    (us.map dirty).sum ≤ (us.map debt).sum ∧
    (us.map debt).sum + (us.map Slice.a).sum + (us.map Slice.b).sum =
      2 * (us.map Slice.f).sum := by
  induction us with
  | nil => simp
  | cons u t ih =>
    have := u.fa
    have := u.fb
    simp only [List.map_cons,List.sum_cons,dirty,debt] at *
    split <;> omega

theorem localBudget (us : List Slice) (r k : Nat)
    (le : (us.map Slice.f).sum ≤ r)
    (size : (us.map Slice.a).sum + (us.map Slice.b).sum + k = 2*r) :
    (us.map dirty).sum ≤ k := by
  have := telescope us
  omega

/-- Components which are singletons need no seeds. A directed
cycle needs one, and every long cycle has length at least four. -/
theorem simple (d k pairs long : Nat)
    (size : 2*pairs + 4*long + k ≤ 2*d)
    (bill : 2*d ≤ d + k + (pairs + long)) :
    2*d ≤ 2*pairs + 3*k := by omega

end
end LinearMatroid.SeedCharge
