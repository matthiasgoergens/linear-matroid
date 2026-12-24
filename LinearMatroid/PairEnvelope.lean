import LinearMatroid.Cover

/-! Pack consecutive rank-one doubletons, allowing arbitrary intervening
singletons. Skipping a singleton in the prefix costs at most one pair. -/
namespace LinearMatroid.PairEnvelope
open Classical
noncomputable section
variable {α : Type}

def good (M : Rank α) (A : Mask α) (x y : α) :=
  M.r (add x A) = M.r A + 1 ∧ M.r (add y A) = M.r A + 1 ∧
  M.r (add y (add x A)) = M.r A + 1

/-- Prefix rank gaps can only decrease as common labels are appended. -/
theorem step (M : Rank α) (A D : Mask α) (sub : Sub D A) (x : α) :
    M.r (add x A) + M.r D ≤ M.r (add x D) + M.r A :=
  M.diminish x D A sub

theorem pair (M : Rank α) (A D : Mask α) (sub : Sub D A) (x y : α)
    (h : good M A x y) :
    (if good M D x y then 0 else 1) + M.r (add y (add x A)) + M.r D ≤
      M.r (add y (add x D)) + M.r A := by
  obtain ⟨a,b,c⟩ := h
  have := step M A D sub x
  have := step M A D sub y
  have := M.step x D
  have := M.step y D
  have := M.step y (add x D)
  unfold good
  split <;> omega

/-- Intervening singletons are represented by none in the second field. -/
def extend (A : Mask α) (z : α × Option α) : Mask α :=
  match z.2 with
  | none => add z.1 A
  | some y => add y (add z.1 A)

def score (M : Rank α) (A : Mask α) : List (α × Option α) → Nat
  | [] => 0
  | z::zs => (match z.2 with
    | none => 0
    | some y => if good M A z.1 y then 1 else 0) + score M (extend A z) zs

theorem suffix (M : Rank α) (A D : Mask α) (sub : Sub D A)
    (e : α) (gap : A = add e D) (zs : List (α × Option α)) :
    score M A zs + M.r D ≤ score M D zs + M.r A := by
  induction zs generalizing A D with
  | nil => rw [gap]; simpa [score] using (M.step e D).1
  | cons z zs ih =>
    have inc (x : α) {U V : Mask α} (s : Sub U V) : Sub (add x U) (add x V) :=
      fun j h => h.imp_right (s j)
    have next : Sub (extend D z) (extend A z) := by
      unfold extend
      split
      · exact inc _ sub
      · exact inc _ (inc _ sub)
    have le : extend A z = add e (extend D z) := by
      rw [gap]
      unfold extend
      split <;> funext j <;> simp [add] <;> grind
    have bound := ih _ _ next le
    obtain ⟨x,_|y⟩ := z
    · have := step M A D sub x
      simp [score,extend] at bound ⊢
      omega
    have h := step M (add x A) (add x D) (inc x sub) y
    have := step M A D sub x
    simp only [score,extend] at bound ⊢
    by_cases g : good M A x y
    · have hpair := pair M A D sub x y g
      by_cases w : good M D x y <;> simp [g,w] at hpair ⊢ <;> omega
    · simp [g]; split <;> omega

theorem skip (M : Rank α) (D : Mask α) (e : α) (zs : List (α × Option α)) :
    score M (add e D) zs ≤ score M D zs + 1 := by
  have := suffix M (add e D) D (fun _ h => Or.inr h) e rfl zs
  have := M.step e D
  omega

/-- If e is in a counted pair, retaining just its partner leaves
no rank gap, so no subsequent pair is lost. -/
theorem keepPartner (M : Rank α) (D : Mask α) (x e : α)
    (h : good M D x e) (zs : List (α × Option α)) :
    score M (add e (add x D)) zs ≤ score M (add x D) zs := by
  have := suffix M (add e (add x D)) (add x D) (fun _ z => Or.inr z) e rfl zs
  unfold good at h
  omega

theorem lower (n p s : Nat) (loss : s ≤ p + (2*s - n)) (fits : n ≤ 2*s) :
    n ≤ p+s := by omega

end
end LinearMatroid.PairEnvelope
