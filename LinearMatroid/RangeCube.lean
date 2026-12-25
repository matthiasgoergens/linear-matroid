import LinearMatroid.RangeUnion

/-! Independent promotion of initially losing minimal labels. -/
namespace LinearMatroid.RangeCube
open ChainRange RangeUnion Classical
noncomputable section
variable {α : Type} {p t u : Rel α} {M : Rank α} {W : Mask α}
def front (S : Mask α) (u : Rel α) (x y : α) :=
  (S x ∧ ¬S y) ∨ ((S x ↔ S y) ∧ u x y)

theorem lawful (eu : Ext p u) (free : ∀ x, W x → ∀ y, ¬p y x)
    {S : Mask α} (sub : Sub S W) : Ext p (front S u) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro x; have := eu.irr x; unfold front; grind
  · intro x y z
    have r : u x y → u y z → u x z := fun i j => eu.tr i j
    unfold front; grind
  · intro x y n; have := eu.tot x y n; unfold front; grind
  · intro x y h
    have := eu.keep h
    have n : ¬S y := fun a => free y (sub y a) x h
    unfold front; grind

/-- The selected subset wins and the other candidates still lose. -/
theorem selected (old : ∀ x, W x → ¬win M u x)
    (ind : ∀ x, W x → M.r (fun y => W y ∧ y ≠ x) <
      M.r (add x (fun y => W y ∧ y ≠ x)))
    (eu : Ext p u) {S : Mask α} (sub : Sub S W) (x : α) (w : W x) :
    win M (front S u) x ↔ S x := by
  constructor
  · intro h
    apply Classical.byContradiction; intro n
    apply old x w
    refine Rank.smaller ?_ h
    intro y hy; unfold front; grind
  · intro sx
    refine Rank.smaller ?_ (ind x w)
    intro y hy
    have := eu.irr x
    have := sub y
    unfold front at hy; grind

theorem displaced (x y : α) (ne : y ≠ x) (S : Mask α) :
    win M (front (add x S) u) y → win M (front S u) y := by
  intro h
  refine Rank.smaller ?_ h
  intro z hz
  unfold front add at *
  grind

/-- The signed first-order Fourier sum on a fair cube. Each direction
chooses a fixed sign, according to which side contains its label. -/
def avg : Nat → (List Bool → Rat) → Rat
  | 0, f => f []
  | n+1, f => (avg n (fun l => f (true::l)) + avg n (fun l => f (false::l))) / 2

def flow : List Bool → (List Bool → Rat) → Rat
  | [], _ => 0
  | s::ss, f =>
    let a := fun l => f (true::l)
    let b := fun l => f (false::l)
    (flow ss a + flow ss b + (if s then 1 else -1) *
      (avg ss.length a - avg ss.length b)) / 2

theorem energy (ss : List Bool) (f : List Bool → Rat) (c : Rat) :
    2*c*flow ss f + (avg ss.length f)^2 ≤
      (ss.length : Rat)*c^2 + avg ss.length (fun l => (f l)^2) := by
  induction ss generalizing f with
  | nil => simp [flow,avg]
  | cons s ss ih =>
    let a := fun l => f (true::l)
    let b := fun l => f (false::l)
    have ha := ih a
    have hb := ih b
    let x := avg ss.length a
    let y := avg ss.length b
    have sq (z : Rat) : 0 ≤ z*z := by
      by_cases h : 0 ≤ z
      · exact Rat.mul_nonneg h h
      have k : 0 ≤ -z := by grind
      have := Rat.mul_nonneg k k
      grind
    have plus := sq (2*c - x + y)
    have minus := sq (2*c + x - y)
    simp only [List.length_cons,flow,avg]
    unfold x y a b at *
    cases s <;> simp <;> grind

theorem second (n : Nat) (f : List Bool → Rat)
    (unit : ∀ l, l.length = n → -1 ≤ f l ∧ f l ≤ 1) :
    avg n (fun l => (f l)^2) ≤ 1 := by
  induction n generalizing f with
  | zero =>
    have z := unit [] rfl
    have := Rat.mul_nonneg (show 0 ≤ 1-f [] by grind) (show 0 ≤ 1+f [] by grind)
    simp only [avg]; grind
  | succ n ih =>
    have a := ih (fun l => f (true::l)) (fun l e => unit _ (by simp [e]))
    have b := ih (fun l => f (false::l)) (fun l e => unit _ (by simp [e]))
    simp only [avg]; grind

structure Row where
  mass : Rat
  signs : List Bool
  score : List Bool → Rat

def cost (rs : List Row) := (rs.map Row.mass).sum
def charge (rs : List Row) := (rs.map fun r => r.mass * flow r.signs r.score).sum

/-- Normalise each nonconstant cut to [-1,1], absorbing its range
into its mass. The charge premise counts covered cube directions. -/
theorem square (n : Nat) (rs : List Row)
    (ok : ∀ r ∈ rs, 0 ≤ r.mass ∧ r.signs.length = n ∧
      ∀ l, l.length = n → -1 ≤ r.score l ∧ r.score l ≤ 1)
    (cover : (n : Rat) ≤ charge rs) : (n : Rat) ≤ cost rs ^ 2 := by
  have sum (c : Rat) : 2*c*charge rs ≤ cost rs * ((n : Rat)*c^2+1) ∧ 0 ≤ cost rs := by
    clear cover
    induction rs with
    | nil => simp [charge,cost]
    | cons r rs ih =>
      obtain ⟨w,h,b⟩ := ok r (by simp)
      specialize ih (fun y m => ok y (by simp [m]))
      have z := energy r.signs r.score c
      rw [h] at z
      have := second n r.score b
      have aa : 0 ≤ (avg n r.score)^2 := by
        have t (x : Rat) : 0 ≤ x^2 := by
          by_cases p : 0 ≤ x
          · have := Rat.mul_nonneg p p; grind
          have q : 0 ≤ -x := by grind
          have := Rat.mul_nonneg q q; grind
        exact t _
      have gap : 0 ≤ (n : Rat)*c^2+1 - 2*c*flow r.signs r.score := by grind
      have := Rat.mul_nonneg w gap
      simp only [charge,cost,List.map_cons,List.sum_cons] at ih ⊢
      grind
  clear ok
  generalize cost rs = k, charge rs = q, (n : Rat) = d at *
  have nn := (sum 1).2
  by_cases z : k = 0
  · have h := (sum 1).1; rw [z] at h ⊢; simp at h ⊢
    grind
  have h := (sum (k)⁻¹).1
  have inv : k * (k)⁻¹ = 1 := by grind
  have diff : 0 ≤ k * (d*((k)⁻¹)^2+1) -
      2*(k)⁻¹*q := by grind
  have mul : k * (k * (d*(k⁻¹)^2+1) - 2*k⁻¹*q) = d+k^2-2*q := by
    calc
      _ = d*(k*k⁻¹)^2+k^2-2*(k*k⁻¹)*q := by grind
      _ = _ := by rw [inv]; grind
  have z2 := Rat.mul_nonneg nn diff
  rw [mul] at z2
  grind
end
end LinearMatroid.RangeCube
