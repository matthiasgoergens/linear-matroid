import LinearMatroid.SlotColumns

/-! A proxy optimum reduces the proof of all rejections to the rows.
The ambient rank interface uses only diminishing returns and unit steps. -/
namespace LinearMatroid.RowContraction
open Freeze SlotColumns
variable {α : Type} (M N : Rank α)

def rows (B A : Mask α) := fun b => B b ∧ Closed N A b

def Lift (B : Mask α) := ∀ A x, Closed N A x → Closed M (join A (rows N B A)) x

theorem weaken {D H : Mask α} {x : α} (s : Sub D H) (h : Closed M D x) :
    Closed M H x := by
  have := M.diminish x D H s
  have := M.step x H
  unfold Closed at *
  omega

theorem own {A : Mask α} {x : α} (h : A x) : Closed M A x := by
  have e : add x A = A := by funext z; simp only [add]; grind
  unfold Closed
  rw [e]

/-- Scores of the block construction when the shared row set is fixed.
A selected row is free, and the score marginal dominates the true
marginal with these rows contracted. Scores off the allowed domain
can be arbitrary. -/
theorem fromScores (B : Mask α) (score : Mask α → Mask α → Nat)
    (attain : ∀ A, ∃ Z, Sub Z B ∧ score A Z = N.r A)
    (lower : ∀ A Z, Sub Z B → N.r A ≤ score A Z)
    (free : ∀ A Z, Sub Z B → ∀ b, Z b → score (add b A) Z ≤ score A Z)
    (step : ∀ A Z, Sub Z B → ∀ x,
      M.r (add x (join A Z)) + score A Z ≤ M.r (join A Z) + score (add x A) Z) :
    Lift M N B := by
  intro A x h
  obtain ⟨Z,z,e⟩ := attain (add x A)
  have f := step A Z z x
  have := M.step x (join A Z)
  have := lower A Z z
  unfold Closed at h
  have sub : Sub Z (rows N B A) := by
    intro b hb
    refine ⟨z b hb,?_⟩
    have := N.step b A
    have := free A Z z b hb
    have := lower (add b A) Z z
    unfold Closed
    omega
  exact weaken M (D := join A Z) (fun y hy => hy.imp_right (sub y))
    (by unfold Closed; omega)

variable (xs : List α) (full : ∀ x, x ∈ xs)
include xs full

/-- Each row may use witnesses with strictly smaller prerequisite sets.
Weights of the witnesses themselves are immaterial. -/
theorem propagate (B W : Mask α) (D : α → Mask α) (depth : α → Nat)
    (localSpan : ∀ b, B b → Closed M
      (join (join W (D b)) (fun c => B c ∧ depth c < depth b ∧ Sub (D c) (D b))) b) :
    ∀ b, B b → Closed M (join W (D b)) b := by
  suffices ∀ n b, depth b < n → B b → Closed M (join W (D b)) b from
    fun b hb => this (depth b + 1) b (by omega) hb
  intro n
  induction n with
  | zero => intro b h; omega
  | succ n ih =>
    intro b h hb
    apply through M xs full _ (localSpan b hb)
    intro c hc
    rcases hc with hc | ⟨bc,lt,s⟩
    · exact own M hc
    · exact weaken M (fun y hy => hy.imp_right (s y)) (ih c (by omega) bc)

/-- Row tests imply all outsider tests on every subset of the forecast. -/
theorem reduce (B W Y : Mask α) (D : α → Mask α)
    (lifted : Lift M N B)
    (req : ∀ A, Sub A Y → ∀ b, B b → Closed N A b → Sub (D b) A)
    (shield : ∀ b, B b → Closed M (join W (D b)) b)
    (A : Mask α) (sub : Sub A Y) (x : α) (h : Closed N A x) :
    Closed M (join W A) x := by
  apply through M xs full _ (lifted A x h)
  intro b hb
  rcases hb with ha | ⟨bb,cb⟩
  · exact own M (Or.inr ha)
  · exact weaken M (fun y hy => hy.imp_right (req A sub b bb cb y)) (shield b bb)

/-- An actual winner in the contracted restriction lifts, even though
the other proxy winners need not be independent in the original rank. -/
theorem certify (W A P : Mask α) (x : α)
    (sp : Spans M (join W A) P)
    (win : M.r (join W A) < M.r (add x (join W A))) :
    M.r P < M.r (add x P) := by
  have := M.step x P
  by_cases h : Closed M P x
  · have := through M xs full sp h
    unfold Closed at this
    omega
  unfold Closed at h
  omega

/-- Grouping rows with a shared deadline costs at most the rank
gap on their joint prerequisites. This applies to nested deadlines
as well as incomparable ones. -/
theorem groupBill (A C U : Mask α) (sub : Sub A U)
    (needs : Spans N A C) (weak : ∀ S, M.r S ≤ N.r S) :
    M.r (join U C) - M.r U ≤ N.r A - M.r A := by
  have e := absorb N xs full needs
  have h := weak (join A C)
  have t := Freeze.dr M xs full sub C
  omega

/-- At a deadline all unscheduled rows of the group are spanned
by the prefix and the paid rows. Any alternative universal payment
must meet the same cumulative rank bill. -/
theorem lowerStep (A C W : Mask α) (covers : Spans M (join W A) C) :
    M.r (join A C) - M.r A +
      (M.r (join W (join A C)) - M.r (join A C)) =
      M.r (join W A) - M.r A := by
  have e := absorb M xs full covers
  have eq : join W (join A C) = join (join W A) C := by
    funext i; simp only [join, or_assoc]
  rw [eq,e]
  have := HalfGraph.mono M xs full (X := A) (Y := join A C) (fun _ h => .inl h)
  have := HalfGraph.mono M xs full (X := join A C) (Y := join (join W A) C)
    (fun _ h => h.imp_left Or.inr)
  omega

end LinearMatroid.RowContraction
