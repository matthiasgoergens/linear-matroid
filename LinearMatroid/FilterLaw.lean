import LinearMatroid.HiddenHierarchy

/-! Exact size-bias law of Karger rejections, including fixed-rank samples.
Scan cheapest first. A is the sample already taken. The counters specify
final rank, remaining sampled rejections and remaining total rejections. -/
namespace LinearMatroid.FilterLaw
open Classical
noncomputable section
variable {α : Type} (M : Rank α)

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n (k+1) + binom n k

def hist : List α → Mask α → Nat → Nat → Nat → Nat
  | [], A, j, h, d => if M.r A = j ∧ h = 0 ∧ d = 0 then 1 else 0
  | x::t, A, j, h, d =>
    if M.r A < M.r (add x A) then
      hist t A j h d + hist t (add x A) j h d
    else match d with
    | 0 => 0
    | d+1 => hist t A j h d + match h with
      | 0 => 0
      | h+1 => hist t (add x A) j h d

variable (xs : List α) (full : ∀ x, x ∈ xs)
include xs full

theorem same (t : List α) {A B : Mask α} (ab : Sub A B) (e : M.r A = M.r B)
    (j h d : Nat) : hist M t A j h d = hist M t B j h d := by
  induction t generalizing A B h d with
  | nil => simp [hist,e]
  | cons x t ih =>
    have a := M.diminish x A B ab
    have b := HiddenHierarchy.mono M xs full
      (A := add x A) (B := add x B) (fun y v => v.imp_right (ab y))
    have aa : Sub (add x A) (add x B) := fun y v => v.imp_right (ab y)
    have eq : M.r (add x A) = M.r (add x B) := by
      have := M.step x A
      have := M.step x B
      omega
    cases d <;> cases h <;> simp only [hist,e,eq,ih ab e,ih aa eq]

theorem law (t : List α) (A : Mask α) (j h d : Nat) :
    hist M t A j h d = binom d h * hist M t A j 0 d := by
  induction t generalizing A h d with
  | nil => cases d <;> cases h <;> simp [hist,binom]
  | cons x t ih =>
    simp only [hist.eq_def M (x::t)]
    by_cases b : M.r A < M.r (add x A)
    · rw [ite_eq_left b,ite_eq_left b,ih A h d,ih (add x A) h d,Nat.mul_add]
    rw [ite_eq_right b,ite_eq_right b]
    have eq : M.r A = M.r (add x A) := by have := M.step x A; omega
    cases d with
    | zero => simp
    | succ d =>
      cases h with
      | zero => simp [binom]
      | succ h =>
        simp only [Nat.add_zero,binom]
        rw [← same M xs full t (A := A) (B := add x A) (fun _ => Or.inr) eq j h d, ih A (h+1) d, ih A h d,
          Nat.add_mul]

omit xs full in
theorem step (t : List α) (A : Mask α) (x : α) (j d : Nat) :
    hist M (x::t) A j 0 d =
    if M.r A < M.r (add x A) then hist M t A j 0 d + hist M t (add x A) j 0 d
    else if d = 0 then 0 else hist M t A j 0 (d-1) := by
  cases d <;> simp [hist]

theorem swap (t : List α) (A : Mask α) (x y : α) (j d : Nat) :
    hist M (x::y::t) A j 0 d = hist M (y::x::t) A j 0 d := by
  have comm : add x (add y A) = add y (add x A) := by
    funext z; simp [add,or_left_comm]
  have a := M.step x A
  have b := M.step y A
  have c := M.step y (add x A)
  have e := M.step x (add y A)
  rw [comm] at e
  have f := M.diminish y A (add x A) (fun _ => Or.inr)
  have g (d : Nat) : M.r (add y (add x A)) = M.r (add x A) →
      M.r (add y (add x A)) = M.r (add y A) →
      hist M t (add x A) j 0 d = hist M t (add y A) j 0 d := by
    intro p q
    rw [same M xs full t (A := add x A) (B := add y (add x A))
      (fun _ => Or.inr) p.symm,←comm]
    rw [same M xs full t (A := add y A) (B := add x (add y A))
      (fun _ => Or.inr) (comm.symm ▸ q.symm)]
  have g₀ := g d
  have g₁ := g (d-1)
  simp only [step,comm]
  grind

theorem invariant {t u : List α} (p : t.Perm u) (A : Mask α) (j h d : Nat) :
    hist M t A j h d = hist M u A j h d := by
  rw [law M xs full t,law M xs full u]
  suffices hist M t A j 0 d = hist M u A j 0 d by rw [this]
  induction p generalizing A d with
  | nil => rfl
  | cons x _ ih => simp only [step,ih]
  | swap => exact swap M xs full _ _ _ _ _ _
  | trans _ _ f g => exact (f A d).trans (g A d)

end
end LinearMatroid.FilterLaw
