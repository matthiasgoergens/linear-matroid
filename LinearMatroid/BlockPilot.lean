import LinearMatroid.ProjectedVariation

/-! A modular imbalance on the hidden coordinates pays for visible errors. -/
namespace LinearMatroid.BlockPilot
open SplitWidth ProjectedVariation Classical
noncomputable section
variable {α β : Type}

def price (w : β → Int) (bits : List β) (s : Mask β) : Int :=
  (bits.map fun i => if s i then w i else 0).sum

def bill (w : β → Int) (bits : List β) : Nat :=
  (bits.map fun i => (w i).toNat).sum

theorem modular (w : β → Int) (bits : List β) (a b : Mask β) :
    price w bits (meet a b) + price w bits (SplitWidth.join a b) =
      price w bits a + price w bits b := by
  induction bits with
  | nil => simp [price]
  | cons i t ih =>
    unfold price at *
    by_cases ha : a i <;> by_cases hb : b i <;>
      simp [meet,SplitWidth.join,ha,hb] at * <;> omega

theorem limit (w : β → Int) (bits : List β) :
    Cap (price w bits) (bill w bits) := by
  apply sound (p := price (fun i => max 0 (w i)) bits)
  induction bits with
  | nil => constructor <;> simp [price,bill]
  | cons i t ih =>
    constructor
    · intro x
      have h := ih.bounds x
      unfold price bill at *
      by_cases a : x i <;> simp [a] at h ⊢ <;> omega
    · intro x y e
      have h := ih.up x y e
      have := e i
      unfold price at *
      by_cases a : x i <;> by_cases b : y i <;> simp [a,b] at h this ⊢ <;> omega
    · intro x y e
      have h := ih.rest x y e
      have := e i
      unfold price at *
      by_cases a : x i <;> by_cases b : y i <;> simp [a,b] at h this ⊢ <;> omega

/-- The ideal lower support is attained with zero residual at each prefix. -/
theorem corrected (f : Mask α → Mask β → Int) (w : β → Int)
    (bits : List β) (x : Mask α) (v : Int)
    (low : ∀ z, v + price w bits z ≤ f x z)
    (tight : ∃ z, f x z = v + price w bits z) :
    Opt (fun z => f x z - price w bits z) v := by
  obtain ⟨z,e⟩ := tight
  exact ⟨⟨z,by simp [e]⟩,fun y => by dsimp only; have := low y; omega⟩

theorem charge (f : Mask α → Mask β → Int) (w : β → Int)
    (bits : List β) (sf : Joint f) (F G : Mask α → Int)
    (finiteMin : ∀ c : Mask β → Int, ∃ m, Opt c m)
    (ideal : ∀ x, Opt (fun z => f x z - price w bits z) (F x))
    (actual : ∀ x, Opt (f x) (G x)) :
    Cap (fun x => G x - F x) (bill w bits) := by
  apply contract (price w bits) _ (limit w bits) (fun _ z => z)
    (fun _ _ _ _ _ e => e) finiteMin (fun x z => f x z - price w bits z) f F G
    (by intros; omega) _ sf ideal actual
  intro x y e a b
  have := sf x y e a b
  have := modular w bits a b
  dsimp only
  omega

end
end LinearMatroid.BlockPilot
