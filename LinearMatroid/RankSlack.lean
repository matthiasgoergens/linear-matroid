import LinearMatroid.LaminarScreen

/-! Closure times and bounded decreasing price sequences for RANK_SLACK.md. -/
namespace LinearMatroid.RankSlack
open LaminarScreen
variable {α : Type} (p : α → Nat)

def early (S : Mask α) (t : Nat) : Mask α := fun x => S x ∧ p x ≤ t

/-- A sequence of distinct closure times above t, in decreasing order. -/
inductive Later (S : Mask α) : Nat → Nat → Prop
  | empty (t) : Later S t 0
  | step {x t m} : S x → t < p x → Later S (p x) m → Later S t (m+1)

variable {p} {S T : Mask α} {m t : Nat}

theorem enlarge (h : Sub S T) (seq : Later p S t m) : Later p T t m := by
  induction seq with
  | empty t => exact .empty t
  | step sx lt _ ih => exact .step (h _ sx) lt ih

/-- Each distinct later time consumes one independent rank. -/
theorem bill (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (flat : ∀ x j, j < p x →
      M.r (fun z => p z ≤ j) < M.r (add x (fun z => p z ≤ j)))
    (seq : Later p S t m) : M.r (early p S t) + m ≤ M.r S := by
  induction seq with
  | empty t => exact rankMono M xs full (fun _ h => h.1)
  | @step x t m sx lt _ ih =>
    have gain : M.r (early p S t) < M.r (add x (early p S t)) :=
      Rank.smaller (fun _ h => h.2) (flat x t lt)
    have inc := rankMono M xs full (U := add x (early p S t))
      (V := early p S (p x)) (by
        rintro z (rfl|h)
        · exact ⟨sx, Nat.le_refl _⟩
        exact ⟨h.1,Nat.le_trans h.2 (Nat.le_of_lt lt)⟩)
    omega

/-- A colour is the largest length of a sequence above the quoted cut. -/
def Colour (p : α → Nat) (S : Mask α) (t i : Nat) :=
  Later p S t i ∧ ∀ j, Later p S t j → j ≤ i

/-- Equal colours force monotone prices even if the quoted element
itself is an outsider. -/
theorem colourOrder {a b i : Nat} (sub : Sub S T)
    (real : ∃ x, S x ∧ p x = a) (left : Colour p S a i)
    (right : Colour p T b i) : a ≤ b := by
  obtain ⟨x,sx,rfl⟩ := real
  apply Nat.le_of_not_lt
  intro lt
  have h := right.2 _ (.step (sub x sx) lt (enlarge sub left.1))
  omega

/-- A pack reused on the lower side can take the largest demanded cut. -/
theorem compatible {q upper lower rep : Nat}
    (lo : q ≤ lower) (hi : upper ≤ q)
    (u : rep ≤ upper) (l : lower < rep) : False := by omega

end LinearMatroid.RankSlack
