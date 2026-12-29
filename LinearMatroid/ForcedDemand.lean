import LinearMatroid.FaceRepair

/-! Signed correction for a hidden layer and monotone overload maximisers. -/
namespace LinearMatroid.ForcedDemand
open FaceRepair SplitWidth
variable {α : Type}

/-- Shift a signed cost H by an additive w so it is nonnegative.
Subtract w from the resulting base. The two monotone differences
z-y and w-y have total mass H(full) - 2 min H. -/
theorem signed (H : Mask α → Int) (h w : Price α)
    (shift : ∀ A, H A = (h A : Int) - w A)
    (sh : SubCost h) (mw : ModPrice w) (l : List α) (all : ∀ i, i ∈ l) :
    ∃ (p n : Mask α → Int) (T : Mask α),
      (∀ A B, le A B → p A ≤ p B ∧ n A ≤ n B) ∧
      p bot = 0 ∧ n bot = 0 ∧
      (∀ A, p A - n A ≤ H A ∧ H T ≤ H A) ∧
      p top - n top = H top ∧ p top + n top = H top - 2 * H T ∧
      (∀ A B, (p (meet A B) - n (meet A B)) + (p (join A B) - n (join A B)) =
        (p A - n A) + (p B - n B)) := by
  obtain ⟨y,z,T,my,mz,ok,eq,t,ub⟩ := repair h w sh mw l all
  refine ⟨fun A => (z A : Int) - y A, fun A => (w A : Int) - y A, T,
    fun A B s => ?_, ?_, ?_, fun A => ?_, ?_, ?_, fun A B => ?_⟩
  all_goals try dsimp only
  · have := diffMono y z my mz (fun A => (ok A).2.1) A B s
    have := diffMono y w my mw (fun A => (ok A).1) A B s
    omega
  · simp [mz.1,my.1]
  · simp [mw.1,my.1]
  · have := (ok A).2.2
    have := ub A
    rw [shift A,shift T]
    omega
  · rw [shift top]; omega
  · rw [shift top,shift T]; omega
  · have := mw.2.2 A B
    have := mz.2.2 A B
    omega

/-- More sampled blocks can only enlarge the greatest overloaded set. -/
theorem largest (f d : Mask α → Int) (A B : Mask α)
    (superM : ∀ X Y, f X + f Y ≤ f (meet X Y) + f (join X Y))
    (mono : ∀ X Y, le X Y → d X ≤ d Y)
    (first : ∀ X, f X ≤ f A)
    (last : ∀ X, f B + d B ≤ f X + d X → le X B) : le A B := by
  have p := superM A B
  have u := first (meet A B)
  have v := mono B (join A B) (fun _ h => .inr h)
  have w := last (join A B) (by omega)
  exact fun i h => w i (.inl h)

/-- Conditional on the other coins, one block's bias is bounded by
the bias of a common height function times its block size. -/
theorem bias (q s a b u v : Nat) (up : u ≤ v)
    (detect : a < b → u < v) (cap : b ≤ s) :
    q*b + s*(v+(q-1)*u) ≤ b + (q-1)*a + s*(q*v) ∨ q = 0 := by
  cases q with
  | zero => exact .inr rfl
  | succ k =>
    have h : b + s*u ≤ a + s*v := by
      by_cases g : a < b
      · have := Nat.mul_le_mul_left s (show u+1 ≤ v from detect g)
        rw [Nat.mul_add,Nat.mul_one] at this
        omega
      · have := Nat.mul_le_mul_left s up
        omega
    have := Nat.mul_le_mul_left k h
    left
    simp only [Nat.add_sub_cancel]
    grind
end LinearMatroid.ForcedDemand
