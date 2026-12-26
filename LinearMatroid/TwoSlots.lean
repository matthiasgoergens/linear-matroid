import LinearMatroid.WindowSample

/-! Two possible positions for each outsider around a fixed candidate
order. Only the outsiders in the Hall test need a blue position. -/
namespace LinearMatroid.TwoSlots
open Classical WindowSample
noncomputable section
variable {α β γ : Type}

structure Slots (α β γ : Type) where
  pos : α → Nat
  lo : α → Nat
  hi : α → Nat
  X : Mask α
  S : Mask α
  row : α → γ
  col : α → β

variable (p : Slots α β γ)

def active (R : Mask β) (y : α) := ¬ p.S y ∨ R (p.col y)

def interval (x y : α) :=
  p.lo y ≤ p.pos x ∧ p.pos x < p.hi y

def before (R : Mask β) (x y : α) :=
  if p.X y then p.pos y < p.pos x
  else p.lo y ≤ p.pos x ∧ (active p R y ∨ p.hi y ≤ p.pos x)

def allowed (x y : α) :=
  interval p x y ∧ p.row y = p.row x ∧ p.col y = p.col x

/-- In the row minor, unselected basis labels outside the row
are contracted. -/
def localPre (R : Mask β) (x : α) : Mask α :=
  fun y => if p.row y = p.row x then before p R x y else p.X y

theorem shrink (x : α) (none : ∀ y, p.S y → ¬ allowed p x y)
    (R : Mask β) :
    Sub (localPre p (put R (p.col x) True) x) (localPre p R x) := by
  intro y
  have := none y
  simp only [localPre,before,active,allowed,interval,put] at *
  split <;> grind

def bit (M : Rank α) (x : α) (R : Mask β) :=
  if M.r (localPre p R x) < M.r (add x (localPre p R x)) then 1 else 0

theorem better (M : Rank α) (x : α) (none : ∀ y, p.S y → ¬ allowed p x y)
    (R : Mask β) : bit p M x R ≤ bit p M x (put R (p.col x) True) := by
  have := Rank.smaller (M := M) (x := x) (shrink p x none R)
  unfold bit
  split <;> split <;> omega

theorem blueLoses (M : Rank α) (y : α) (R : Mask β) (blue : ¬ active p R y)
    (pre : Mask α) (place : ∀ x, p.X x → ¬ before p R x y → pre x)
    (out : ¬p.X y) (support : Mask α)
    (span : M.r (add y support) ≤ M.r support)
    (ends : ∀ x, support x → p.X x ∧ p.pos x < p.hi y) :
    M.r (add y pre) ≤ M.r pre := by
  apply Nat.le_of_not_gt; intro h
  apply Nat.not_lt_of_ge span
  refine Rank.smaller ?_ h
  intro x hx
  obtain ⟨ins,lt⟩ := ends x hx
  exact place x ins (by simp [before,out,blue,lt])

theorem redLoses (M : Rank α) (x : α) (R : Mask β) (redX : R (p.col x))
    (support : Mask α) (span : M.r (add x support) ≤ M.r support)
    (starts : ∀ y, support y → ¬ p.X y ∧ p.lo y ≤ p.pos x)
    (link : ∀ y, support y → p.S y → interval p x y → p.col y = p.col x) :
    M.r (add x (before p R x)) ≤ M.r (before p R x) := by
  apply Nat.le_of_not_gt; intro h
  apply Nat.not_lt_of_ge span
  refine Rank.smaller ?_ h
  intro y hy
  obtain ⟨out,le⟩ := starts y hy
  have := link y hy
  simp only [before,out,ite_false,active,interval] at *
  grind

def upper (M : Rank α) (x : α) (R : Mask β) :=
  bit p M x (put R (p.col x) True)

theorem stable (M : Rank α) (x : α) (R T : Mask β)
    (agree : ∀ y, y ≠ p.col x → R y = T y) :
    upper p M x R = upper p M x T := by
  have e : put R (p.col x) True = put T (p.col x) True := by
    funext y; by_cases h : y = p.col x
    · simp [put,h]
    simp [put,h,agree y h]
  simp only [upper,e]

theorem sameRed (M : Rank α) :
    red p.col (upper p M) = red p.col (bit p M) := by
  funext x R
  by_cases h : R (p.col x)
  · have e : put R (p.col x) True = R := by
      funext y; by_cases a : y = p.col x <;> simp [put,a,h]
    simp [red,h,upper,e]
  simp [red,h]

theorem hall (M : Rank α) (cs : List β) (D N S : List α)
    (idc : ∀ x ∈ D, p.col x ∈ cs) (inc : ∀ x ∈ N, p.col x ∈ cs)
    (isc : ∀ x ∈ S, p.col x ∈ cs)
    (none : ∀ x ∈ D, ∀ y, p.S y → ¬ allowed p x y)
    (w b : Nat)
    (low : ∀ R, D.length + num N p.col R ≤
      score D (bit p M) R + score N (red p.col (bit p M)) R + b + num S p.col R)
    (high : ∀ R, score D (red p.col (bit p M)) R +
      score N (red p.col (bit p M)) R ≤ w) :
    D.length + S.length + (D.length + N.length) ≤ 2*(b+S.length) + 4*w := by
  have le (R : Mask β) : score D (bit p M) R ≤ score D (upper p M) R := by
    clear low high idc
    induction D with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      exact Nat.add_le_add (better p M x (none x (by simp)) R)
        (ih (fun z hz => none z (by simp [hz])))
  have h := linearLoss cs D N S p.col (upper p M) idc inc isc
    (fun x _ => stable p M x) w 0 b (by
      intro R; rw [sameRed]; have := le R; have := low R; omega)
    (by rw [sameRed]; exact high)
  omega
end
end LinearMatroid.TwoSlots

namespace LinearMatroid.TwoSlots
variable {α β γ : Type}

/-- A common row through a hub and two crossed column edges obstruct
every order. In the first orientation use (0,1,5,7,6), and in the
second use (8,9,2,4,3). -/
theorem crossed (p : Slots α β γ) (a b hub u v : α)
    (ah : p.row a = p.row hub) (bh : p.row b = p.row hub)
    (bu : interval p b u → p.row b = p.row u)
    (av : interval p a v → p.row a = p.row v)
    (au : interval p a u → p.col a = p.col u)
    (bv : interval p b v → p.col b = p.col v)
    (lu : p.lo u ≤ p.pos a) (hu : p.pos b < p.hi u)
    (lv : p.lo v ≤ p.pos b) (hv : p.pos a < p.hi v) :
    allowed p a u ∨ allowed p b v := by
  rcases Nat.le_total (p.pos a) (p.pos b) with h | h
  · have ia : interval p a u := ⟨lu, Nat.lt_of_le_of_lt h hu⟩
    have ib : interval p b u := ⟨Nat.le_trans lu h, hu⟩
    exact .inl ⟨ia, (ah.trans (bh.symm.trans (bu ib))).symm, (au ia).symm⟩
  · have ib : interval p b v := ⟨lv, Nat.lt_of_le_of_lt h hv⟩
    have ia : interval p a v := ⟨Nat.le_trans lv h, hv⟩
    exact .inr ⟨ib, (bh.trans (ah.symm.trans (av ia))).symm, (bv ib).symm⟩
end LinearMatroid.TwoSlots
