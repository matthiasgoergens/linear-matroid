import LinearMatroid.PosteriorRows

/-! Exponential menu obstruction by choosing one symbol per block.
A row is a candidate price list. Its marks in each block are sparse. -/
namespace LinearMatroid.SwitchAdvice
open LocalLoad
variable {α β : Type}

theorem constSum (xs : List β) (a : Nat) :
    total xs (fun _ => a) = xs.length*a := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change a + total xs _ = _
    rw [ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem step (rs : List α) (xs : List β) (w : α → Nat)
    (hit : α → β → Bool) (pos : 0 < xs.length)
    (few : ∀ r ∈ rs, 255 * xs.countP (hit r) ≤ xs.length) :
    ∃ x ∈ xs, total rs (fun r => if hit r x then 256*w r else w r) ≤
      2 * total rs w := by
  have le : 255 * total xs (bill hit rs w) ≤ xs.length * total rs w := by
    rw [double_count, ← PosteriorRows.times, ← PosteriorRows.times rs w]
    apply mono
    intro r hr
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (few r hr)
  apply Classical.byContradiction
  intro no
  have strict : xs.length * (total rs w + 1) ≤ 255 * total xs (bill hit rs w) := by
    rw [← PosteriorRows.times]
    have h := mono xs (fun _ => total rs w + 1) (fun x => 255 * bill hit rs w x) (by
      intro x hx
      have g : ¬ total rs (fun r => if hit r x then 256*w r else w r) ≤ 2*total rs w :=
        fun h => no ⟨x,hx,h⟩
      rw [increase hit rs w 255 x] at g
      omega)
    rwa [constSum] at h
  rw [Nat.mul_add,Nat.mul_one] at strict
  omega

def hits (f : Nat → α → β → Bool) (r : α) : List β → Nat
  | [] => 0
  | x::xs => hits f r xs + if f xs.length r x then 1 else 0

theorem avoid (rs : List α) (xs : List β) (f : Nat → α → β → Bool)
    (pos : 0 < xs.length)
    (few : ∀ j r, r ∈ rs → 255 * xs.countP (f j r) ≤ xs.length) (t : Nat) :
    ∃ ys : List β, ys.length = t ∧ (∀ y ∈ ys, y ∈ xs) ∧
      total rs (fun r => 256 ^ hits f r ys) ≤ 2^t * rs.length := by
  induction t with
  | zero => exact ⟨[],by simp [hits,constSum]⟩
  | succ t ih =>
    obtain ⟨ys,hy,hm,hw⟩ := ih
    obtain ⟨x,hx,h⟩ := step rs xs (fun r => 256 ^ hits f r ys) (f ys.length) pos (few _)
    refine ⟨x::ys,by simp [hy],by simp [hx]; exact hm,?_⟩
    apply Nat.le_trans _ (Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul_left 2 hw)
      (by simp [Nat.pow_succ,Nat.mul_comm,Nat.mul_left_comm])))
    apply mono
    intro r _
    cases h : f ys.length r x <;> simp [hits,h,Nat.pow_succ,Nat.mul_comm]


theorem member (rs : List α) (w : α → Nat) (r : α) (hr : r ∈ rs) :
    w r ≤ total rs w := by
  induction rs with
  | nil => simp at hr
  | cons a rs ih =>
    change w r ≤ w a + total rs w
    rcases List.mem_cons.mp hr with h | h
    · rw [h]; omega
    have := ih h
    omega

theorem exponential (rs : List α) (xs : List β) (f : Nat → α → β → Bool)
    (pos : 0 < xs.length)
    (few : ∀ j r, r ∈ rs → 255 * xs.countP (f j r) ≤ xs.length) (t : Nat)
    (cover : ∀ ys : List β, ys.length = t → (∀ y ∈ ys, y ∈ xs) →
      ∃ r ∈ rs, t ≤ 4 * hits f r ys) : 2^t ≤ rs.length := by
  obtain ⟨ys,hy,hm,hw⟩ := avoid rs xs f pos few t
  obtain ⟨r,hr,hh⟩ := cover ys hy hm
  have le := Nat.le_trans (member rs _ r hr) hw
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
  rw [← Nat.pow_add]
  apply Nat.le_trans _ le
  change 2^(t+t) ≤ (2^8)^hits f r ys
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- For a list with at least half the selected edges marked, discard
blocks with too many popular symbols. At least a quarter still hit. -/
theorem retained (t s good popular bad K marks : Nat)
    (size : 0 < s) (alphabet : 0 < K)
    (mass : t*s ≤ 2*good)
    (light : 8*good ≤ t*s + 7*(popular*s))
    (cap : bad*(K*s) ≤ 2040*marks)
    (budget : 8*(2040*marks) ≤ t*(K*s)) :
    t ≤ 4*(popular-bad) := by
  have p : 3*t ≤ 7*popular := by
    apply Nat.le_of_mul_le_mul_right _ size
    rw [Nat.mul_assoc,Nat.mul_assoc]
    omega
  have b : 8*bad ≤ t := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos alphabet size)
    rw [Nat.mul_assoc]
    omega
  omega

end LinearMatroid.SwitchAdvice
