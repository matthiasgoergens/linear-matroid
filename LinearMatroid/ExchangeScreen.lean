import LinearMatroid.Cover

/-! Rank conditions for correcting a menu at one reference basis.
The shores consist of the proposal-only and reference-only labels. -/
namespace LinearMatroid.ExchangeScreen
open Classical
noncomputable section
variable {α β : Type}

def diff (X Y : Mask α) : Mask α := fun x => X x ∧ ¬Y x
def union (X Y : Mask α) : Mask α := fun x => X x ∨ Y x
def compl (X : Mask α) : Mask α := fun x => ¬X x

def n (xs : List α) (X : Mask α) : Int := sizeOfMask X xs

theorem split (xs : List α) (X U : Mask α) (sub : Sub U X) :
    n xs X = n xs (diff X U) + n xs U := by
  unfold n sizeOfMask diff
  induction xs with
  | nil => simp [tally]
  | cons i xs ih =>
    have := sub i
    simp only [tally]
    grind

structure Profile (α β : Type) where
  left : List α
  right : List β
  q : Int
  forward : Mask α → Mask β → Int
  reverse : Mask β → Mask α → Int
  inc : ∀ {S T : Mask α} {U V : Mask β}, Sub S T → Sub U V →
    forward S U ≤ forward T V
  mono : ∀ {U V : Mask β} {S T : Mask α}, Sub U V → Sub S T →
    reverse U S ≤ reverse V T
  complementary : ∀ X Y, forward X Y =
    n left X + n right Y - q + reverse (compl Y) (compl X)

variable (P : Profile α β) (edge : α → β → Prop)

def rows (U : Mask α) : Mask β := fun b => ∃ a, U a ∧ edge a b
def cols (V : Mask β) : Mask α := fun a => ∃ b, V b ∧ edge a b
def apart (U : Mask α) (V : Mask β) := ∀ a b, U a → V b → ¬edge a b

def safe (t : Int) :=
  ∀ X Y, let U := diff X (cols edge Y)
         let V := diff Y (rows edge X)
         n P.left X + n P.right Y - P.q ≤
           P.forward (diff X U) (diff Y V) + t

def test (t : Int) :=
  ∀ U V, apart edge U V →
    n P.left U + n P.right V ≤
      P.reverse (union (rows edge U) V) (union (cols edge V) U) + t

theorem exactTest (t : Int) : safe P edge t ↔ test P edge t := by
  constructor
  · intro h U V sep
    let X := compl (cols edge V)
    let Y := compl (rows edge U)
    let A := diff X (cols edge Y)
    let B := diff Y (rows edge X)
    have ua : Sub U A := by
      unfold Sub A diff X Y compl cols rows
      unfold apart at sep
      grind
    have vb : Sub V B := by
      unfold Sub B diff X Y compl cols rows
      unfold apart at sep
      grind
    have su : Sub U X := fun i m => (ua i m).1
    have sv : Sub V Y := fun i m => (vb i m).1
    have f : P.forward (diff X A) (diff Y B) ≤ P.forward (diff X U) (diff Y V) := by
      exact P.inc (by unfold Sub diff; unfold Sub at ua; grind)
        (by unfold Sub diff; unfold Sub at vb; grind)
    have eq1 : compl (diff X U) = union (cols edge V) U := by
      funext i; unfold X compl diff union; grind
    have eq2 : compl (diff Y V) = union (rows edge U) V := by
      funext i; unfold Y compl diff union; grind
    specialize h X Y
    change _ ≤ P.forward (diff X A) (diff Y B) + t at h
    rw [P.complementary (diff X U) (diff Y V),eq1,eq2] at f
    have := split P.left X U su
    have := split P.right Y V sv
    omega
  · intro h X Y U V
    have sep : apart edge U V := by
      rintro a b ⟨_,m⟩ ⟨v,_⟩ e
      exact m ⟨b,v,e⟩
    have r : Sub (union (rows edge U) V) (compl (diff Y V)) := by
      rintro b (⟨a,⟨_,m⟩,e⟩|v) ⟨y,no⟩
      · exact m ⟨b,y,e⟩
      · exact no v
    have c : Sub (union (cols edge V) U) (compl (diff X U)) := by
      rintro a (⟨b,⟨_,m⟩,e⟩|u) ⟨x,no⟩
      · exact m ⟨a,x,e⟩
      · exact no u
    specialize h U V sep
    have := P.mono r c
    have := split P.left X U (fun _ m => m.1)
    have := split P.right Y V (fun _ m => m.1)
    rw [P.complementary]
    omega

end
end LinearMatroid.ExchangeScreen
