import LinearMatroid.SplitWidth

/-! Positive variation of interval maxima equals the cheapest nested walk.
The hypotheses use attained interval maxima and a bridge for consecutive
maximizers. No enumeration or finiteness assumption is needed. -/
namespace LinearMatroid.LayerWalk
open SplitWidth
variable {α : Type}

abbrev SetOf (α : Type) := α → Prop
def Within (L R X : SetOf α) := le L X ∧ le X R
def Super (H : SetOf α → Int) :=
  ∀ A B, H A + H B ≤ H (meet A B) + H (join A B)
def Best (H : SetOf α → Int) (L R V : SetOf α) :=
  Within L R V ∧ ∀ X, Within L R X → H X ≤ H V
def Rise (H : SetOf α → Int) (U W : SetOf α) (c : Int) :=
  ∀ X, Within U W X → H X ≤ H U + c

theorem nested {H : SetOf α → Int} {L R A B V Y : SetOf α}
    (super : Super H) (lo : le L A) (hi : le R B)
    (v : Best H L R V) (y : Best H A B Y)
    (greatest : ∀ X, Within A B X → H Y ≤ H X → le X Y) : le V Y := by
  have m := v.2 (meet V Y) ⟨fun i e => ⟨v.1.1 i e, y.1.1 i (lo i e)⟩,
    fun i e => v.1.2 i e.1⟩
  have j := greatest (join V Y) ⟨fun i e => Or.inr (y.1.1 i e),
    fun i e => e.elim (fun h => hi i (v.1.2 i h)) (y.1.2 i)⟩
  have := super V Y
  exact fun i e => j (by omega) i (Or.inl e)

def credit (H : SetOf α → Int) (V U : SetOf α) := H V - H (meet V U)

theorem step {H : SetOf α → Int} {L R A B V Y U W : SetOf α} {c : Int}
    (super : Super H) (_lo : le L A) (hi : le R B)
    (v : Best H L R V) (y : Best H A B Y)
    (u : Within L R U) (w : Within A B W)
    (vy : le V Y) (uw : le U W) (bill : Rise H U W c) :
    max 0 (H Y - H V) + credit H V U ≤ c + credit H Y W := by
  have move (Z : SetOf α) : H (meet Z W) ≤ H (meet Z U) + c := by
    have b := bill (join U (meet Z W)) ⟨fun _ e => Or.inl e,
      fun i e => e.elim (uw i) (fun a => a.2)⟩
    have s := super U (meet Z W)
    rw [show meet U (meet Z W) = meet Z U by
      funext i; simp only [meet]; have := uw i; grind] at s
    omega
  have s := super V (meet Y U)
  rw [show meet V (meet Y U) = meet V U by
    funext i; simp only [meet]; have := vy i; grind] at s
  have l := v.2 (join V (meet Y U)) ⟨fun i e => Or.inl (v.1.1 i e),
    fun i e => e.elim (v.1.2 i) (fun a => u.2 i a.2)⟩
  have t := super V (meet Y W)
  rw [show meet V (meet Y W) = meet V W by
    funext i; simp only [meet]; have := vy i; grind] at t
  have r := y.2 (join V (meet Y W)) ⟨fun i e => Or.inr ⟨y.1.1 i e,w.1 i e⟩,
    fun i e => e.elim (fun a => hi i (v.1.2 i a)) (fun a => y.1.2 i a.1)⟩
  have := move Y
  have := move V
  unfold credit
  omega

def sumSteps (a : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sumSteps a n + a n

def gain (H : SetOf α → Int) (V : Nat → SetOf α) (i : Nat) :=
  max 0 (H (V (i+1)) - H (V i))

theorem optimal {H : SetOf α → Int} {L R V U : Nat → SetOf α} {c : Nat → Int}
    (n : Nat) (super : Super H)
    (best : ∀ i, Best H (L i) (R i) (V i))
    (valid : ∀ i, Within (L i) (R i) (U i))
    (lo : ∀ i, le (L i) (L (i+1))) (hi : ∀ i, le (R i) (R (i+1)))
    (v : ∀ i, le (V i) (V (i+1))) (u : ∀ i, le (U i) (U (i+1)))
    (bill : ∀ i, Rise H (U i) (U (i+1)) (c i))
    (finish : le (V n) (U n)) : sumSteps (gain H V) n ≤ sumSteps c n := by
  have aux (k : Nat) :
      sumSteps (gain H V) k + credit H (V 0) (U 0) ≤
        sumSteps c k + credit H (V k) (U k) := by
    induction k with
    | zero => simp [sumSteps]
    | succ i ih =>
      have e := step super (lo i) (hi i) (best i) (best (i+1)) (valid i)
        (valid (i+1)) (v i) (u i) (bill i)
      rw [sumSteps, sumSteps, gain]
      omega
  have z := (best 0).2 (meet (V 0) (U 0))
    ⟨fun i e => ⟨(best 0).1.1 i e, (valid 0).1 i e⟩,
     fun i e => (best 0).1.2 i e.1⟩
  have a := aux n
  unfold credit at a
  rw [show meet (V n) (U n) = V n by
    funext i; simp only [meet]; have := finish i; grind] at a
  omega

/-- The optimizing chain attains the bound when a step changes one bit. -/
theorem attain {H : SetOf α → Int} {L R V : Nat → SetOf α} (i : Nat)
    (best : ∀ j, Best H (L j) (R j) (V j))
    (bridge : ∀ X, Within (V i) (V (i+1)) X →
      Within (L i) (R i) X ∨ Within (L (i+1)) (R (i+1)) X) :
    Rise H (V i) (V (i+1)) (gain H V i) := by
  intro X h
  unfold gain
  rcases bridge X h with b|b
  · have := (best i).2 X b; omega
  · have := (best (i+1)).2 X b; omega

end LinearMatroid.LayerWalk
