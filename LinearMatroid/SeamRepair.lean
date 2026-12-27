import LinearMatroid.InversionMatch

/-! Transport cost of disagreement pairs crossing seams in a layout. -/
namespace LinearMatroid.SeamRepair
open InversionMatch
variable {α : Type}

/-- P is the layout-block order, with true order Q inside each block. -/
theorem crosses {M : Rank α} {P Q : Order α} (block : α → Nat)
    (stable : ∀ x y, P.pos x < P.pos y → block x < block y ∨ Q.pos x < Q.pos y)
    {x : α} (w : win M P x) (l : ¬win M Q x) :
    ∃ y, paired M P Q x y ∧ block x < block y := by
  obtain ⟨y,h,_⟩ := matching w l
  obtain ⟨a,b⟩ := inversion h
  exact ⟨y,h,(stable x y a).resolve_right (by omega)⟩

/-- Sorted distances from one side of a gap. -/
theorem side (xs : List Nat) (a : Nat)
    (inc : xs.Pairwise (· < ·)) (low : ∀ x ∈ xs, a ≤ x) :
    xs.length * xs.length + 2*a*xs.length ≤ 2*xs.sum + xs.length := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at inc
    have p := low x (by simp)
    have q := ih (a+1) inc.2 (fun y hy => by have := inc.1 y hy; omega)
    simp only [List.length_cons,List.sum_cons,Nat.add_mul,Nat.mul_add,Nat.one_mul,
      Nat.mul_one] at q ⊢
    omega

/-- Left distances start at one, right distances at zero. -/
theorem oneGap (left right : List Nat)
    (l : left.Pairwise (· < ·)) (r : right.Pairwise (· < ·))
    (p : ∀ x ∈ left, 1 ≤ x) (e : right.length = left.length) :
    left.length * left.length ≤ left.sum + right.sum := by
  have h := side left 1 l p
  have g := side right 0 r (fun _ _ => Nat.zero_le _)
  rw [e] at g
  simp only [Nat.mul_one,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at g h
  omega

theorem squareSum (xs : List Nat) :
    xs.sum * xs.sum ≤ xs.length * (xs.map fun x => x*x).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    let n := xs.length
    let s := xs.sum
    let q := (xs.map fun x => x*x).sum
    change s*s ≤ n*q at ih
    change (a+s)*(a+s) ≤ (n+1)*(a*a+q)
    have h : 2*a*s ≤ n*a*a+q := by
      by_cases hn : n = 0
      · have : s = 0 := by rw [hn,Nat.zero_mul] at ih; exact Nat.eq_zero_of_le_zero (by grind)
        simp [this]
      have aux : 2*(n*a)*s ≤ (n*a)*(n*a) + s*s := by
        rcases Nat.le_total (n*a) s with l|l
        · obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le l
          rw [hb]
          grind
        · obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le l
          rw [hb]
          grind
      apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hn)
      grind
    grind

end LinearMatroid.SeamRepair
