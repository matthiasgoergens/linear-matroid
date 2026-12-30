import LinearMatroid.FlagRadius
import LinearMatroid.FaceVotes

/-! One comparison per outsider. At a boundary, a and b are the ranks
on the layer before and after the anchor. -/
namespace LinearMatroid.AnchorRadius

/-- A guessed winner cannot be dearer than an excluded label in its
own or a later layer. The anchors themselves may go either way. -/
theorem closed (cut : Nat → Nat) (mono : ∀ i j, i ≤ j → cut i ≤ cut j)
    (i j x y : Nat) (before : i ≤ j) (take : x ≤ cut i) (skip : cut j ≤ y) :
    ¬ y < x := by
  have := mono i j before
  omega

/-- The face certificate on one layer equals the two local errors
around the anchor, including the prediction on the anchor itself. -/
theorem face (y a b d c : Nat)
    (rank : a ≤ y) (mono : b ≤ d) (unit : a ≤ b+c) :
    let h := b+c-a
    d+c + (y+h) = 2*(a+h) + (y-a + (d-b)) := by
  dsimp
  omega

/-- Before the boundary two local bases covering Y disagree on
twice its nullity. After it two disjoint bases disagree on twice
the remaining rank. -/
theorem witness (y a b d common left right : Nat)
    (unionSize : y + common = 2*a) (rank : a ≤ y)
    (l : left + 2*common = 2*a) (r : right = 2*(d-b)) :
    left + right = 2*(y-a + (d-b)) := by omega

/-- The half bounds apply to Y on the left and its complement
on the right, even when the outcome was chosen adversarially. -/
theorem half (y t a b d : Nat) (size : y ≤ t)
    (left : y ≤ 2*a) (right : 2*(d-b) ≤ t-y) :
    2*(y-a + (d-b)) ≤ t := by omega

/-- Without slot restrictions, a single real anchor drops rank by
at most one. The empty early group attains the half bound. -/
theorem sharp (t a d : Nat) (first : t = 0 ∨ t < 2*a)
    (second : 2*d ≤ t) (drop : a ≤ d+1) : d = t/2 := by omega

/-- In the doubled matroid the rank increment is odd exactly when
the layer size is odd. -/
theorem split (c t d e : Nat) (jump : c+t = 2*(d+e)) (cap : c ≤ 2) :
    2*(t/2) + (if c = 1 then 1 else 0) = t := by
  split <;> omega

/-- Triangle inequality on indistinguishable pairs of inputs. -/
theorem indistinguishable {α : Type} (xs : List α)
    (a b guess : α → Bool) :
    xs.countP (fun x => a x != b x) ≤
      xs.countP (fun x => a x != guess x) + xs.countP (fun x => b x != guess x) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases ha : a x <;> cases hb : b x <;> cases hg : guess x <;> simp <;> omega

end LinearMatroid.AnchorRadius
