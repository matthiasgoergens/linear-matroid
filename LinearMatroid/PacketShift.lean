import Std

/-! Moving packets earlier, with a topological repair. -/
namespace LinearMatroid.PacketShift
variable {α : Type}

/-- A proxy time is the maximum release time over the label's downset. -/
theorem earlier (w release time : α → Nat) (le : α → α → Prop)
    (before : ∀ x y, le x y → w x ≤ w y)
    (advance : ∀ x, release x ≤ w x)
    (upper : ∀ x, release x ≤ time x)
    (attain : ∀ x, ∃ z, le z x ∧ time x = release z)
    (x y : α) (h : w x < release y) : time x < time y := by
  obtain ⟨z,hz,e⟩ := attain x
  have := before _ _ hz
  have := advance z
  have := upper y
  omega

def Extends (P : α → α → Prop) (w : α → Nat) :=
  ∀ a b, P a b → w a < w b

def Strict (w : α → Nat) := ∀ a b, w a = w b → a = b

/-- Use w through x, followed by the remaining labels in proxy order. -/
def mix (w v : α → Nat) (x a : α) :=
  if w a ≤ w x then w a else w x + 1 + v a

theorem transfer (P : α → α → Prop) (w v : α → Nat)
    (ew : Extends P w) (ev : Extends P v) (sw : Strict w) (sv : Strict v)
    (x y : α) (early : ∀ a, w a ≤ w x → v a < v y)
    (win : α → (α → Prop) → Prop)
    (packet : ∀ u, Extends P u → Strict u → u x < u y →
      win y (fun a => u a < u y) → win x (fun a => u a < u x))
    (h : win y (fun a => v a < v y)) : win x (fun a => w a < w x) := by
  have late : w x < w y := by
    have := early y
    omega
  have ext : Extends P (mix w v x) := by
    intro a b ab
    have := ew a b ab
    have := ev a b ab
    unfold mix
    split <;> split <;> omega
  have inj : Strict (mix w v x) := by
    intro a b eq
    unfold mix at eq
    split at eq <;> split at eq
    · exact sw _ _ eq
    · omega
    · omega
    · exact sv _ _ (by omega)
  have first : mix w v x x < mix w v x y := by unfold mix; split <;> split <;> omega
  have left : (fun a => mix w v x a < mix w v x x) = (fun a => w a < w x) := by
    funext a; apply propext; unfold mix; split <;> split <;> omega
  have right : (fun a => mix w v x a < mix w v x y) = (fun a => v a < v y) := by
    funext a; apply propext
    have := early a
    unfold mix; split <;> split <;> omega
  have result := packet _ ext inj first
  rw [left, right] at result; exact result h

/-- Each paid chunk backs as many marks in the previous chunk. -/
theorem shift (xs : List (Nat × Nat)) (h : ∀ z ∈ xs, z.2 ≤ z.1) :
    (xs.map Prod.snd).sum ≤ (xs.map Prod.fst).sum := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    have := h z (by simp)
    specialize ih (fun a ha => h a (by simp [ha]))
    simp only [List.map_cons, List.sum_cons]
    omega

theorem shrink (n p fee w l r left : Nat)
    (chunk : 8*fee ≤ n + 8*p) (large : 8*p ≤ n)
    (primal : r ≤ w+fee) (dual : n ≤ r+l+fee)
    (retire : left+w+l = n) : 2*left ≤ n := by omega

end LinearMatroid.PacketShift

namespace LinearMatroid.PacketShift

/-- A block of C+1 consecutive representatives cannot be in one bucket.
Indices start at one. -/
theorem separate (bucket : Nat → Nat) (j C : Nat)
    (early : C+1 < j) (mono : ∀ a b, 1 ≤ a → a ≤ b → b < j → bucket a ≤ bucket b)
    (cap : ∀ a b, 1 ≤ a → a ≤ b → b < j → bucket a = bucket b → b-a+1 ≤ C) :
    bucket (j-(C+1)) < bucket (j-1) := by
  have m := mono (j-(C+1)) (j-1) (by omega) (by omega) (by omega)
  have h := cap (j-(C+1)) (j-1) (by omega) (by omega) (by omega)
  omega

/-- The two sides can use entirely different collision profiles. -/
theorem coarse (n a b w l r left : Nat)
    (budget : 2*(a+b) ≤ n) (primal : r ≤ w+a) (dual : n ≤ r+l+b)
    (retire : left+w+l = n) : 2*left ≤ n := by omega

end LinearMatroid.PacketShift
