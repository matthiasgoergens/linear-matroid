import LinearMatroid.JointPrice
import LinearMatroid.GuardWindows

/-! Moving from observed predecessor sets A to stronger requirements R.
Lists are expensive first. Each missing rank unit is bought only on arrival.
The residual gap is a refund at the end of the run. -/
namespace LinearMatroid.JointGuards
open Promotion JointPrice Freeze LaminarScreen
variable {α : Type} (M : Rank α) (A R : α → Mask α)

def bill : List α → Nat
  | [] => 0
  | x::t => bill t + (M.r (join (past R t) (R x)) - M.r (join (past R t) (A x)))

private theorem grow (x : α) (t : List α) :
    past R (x::t) = add x (join (past R t) (R x)) := by
  funext z
  simp only [past,add,join,List.mem_cons]
  grind

private theorem inc (h : ∀ x, Sub (A x) (R x)) (t : List α) :
    Sub (past A t) (past R t) := by
  rintro z (m|⟨y,m,g⟩)
  · exact .inl m
  exact .inr ⟨y,m,h y z g⟩

variable {D : Mask α} (xs : List α) (full : ∀ x, x ∈ xs)
include full

theorem account (h : ∀ x, Sub (A x) (R x)) {f : Mask α → Nat}
    (p : Price M D R f) {l : List α} (u : Run M D A l) :
    l.length + M.r (past R l) ≤ f (past R l) + bill M A R l + M.r (past A l) := by
  induction u with
  | nil =>
    rw [show past A [] = past R [] by funext z; simp [past]]
    simp [bill]
  | @cons x t _ d w ih =>
    have a := dr M xs full (inc A R h t) (A x)
    have b := rankMono M xs full (show Sub (join (past R t) (A x))
        (join (past R t) (R x)) from fun z v => Or.imp id (h x z) v)
    have c := p.mono (show Sub (past R t) (join (past R t) (R x))
        from fun _ v => Or.inl v)
    have e := p.mono (show Sub (join (past R t) (R x))
        (add x (join (past R t) (R x))) from fun _ v => Or.inr v)
    have g := p.charge x (join (past R t) (R x)) d (fun _ v => Or.inr v)
    have j := (M.step x (join (past R t) (R x))).2
    rw [grow,grow,bill,List.length_cons]
    omega

theorem transfer (h : ∀ x, Sub (A x) (R x)) {b k : Nat}
    (strong : ∀ l, Run M D R l → l.length ≤ b)
    (cost : ∀ l, Run M D A l →
      bill M A R l + M.r (past A l) ≤ k + M.r (past R l))
    (l : List α) (u : Run M D A l) : l.length ≤ b + k := by
  obtain ⟨f,p,e⟩ := (dual M D R b).mp strong
  have a := account M A R xs full h p u
  have c := cost l u
  have g := p.mono (show Sub (past R l) allItems from fun _ _ => trivial)
  omega

/-- A common source set bounds even the gross bill, without the refund. -/
theorem shared (H : Mask α) (cover : ∀ x, Sub (R x) (join (A x) H))
    (l : List α) :
    bill M A R l + M.r (join (past R l) H) ≤ M.r H + M.r (past R l) := by
  induction l with
  | nil =>
    rw [show join (past R []) H = H by funext z; simp [past,join]]
    simp [bill]
  | cons x t ih =>
    let S := past R t
    let U := join S (A x)
    let V := join S (R x)
    let W := add x V
    have a := dr M xs full (show Sub S U from fun _ v => .inl v) H
    have b := rankMono M xs full (show Sub (join V H) (join U H) by
      rintro z ((v|v)|v)
      · exact .inl (.inl v)
      · exact Or.imp_left Or.inr (cover x z v)
      exact .inr v)
    have c := dr M xs full (show Sub V W from fun _ v => .inr v) H
    have d := dr M xs full (show Sub S W from fun _ v => .inr (.inl v)) H
    rw [grow,bill]
    change bill M A R t + (M.r V - M.r U) + M.r (join W H) ≤ M.r H + M.r W
    change bill M A R t + M.r (join S H) ≤ M.r H + M.r S at ih
    omega
end LinearMatroid.JointGuards
