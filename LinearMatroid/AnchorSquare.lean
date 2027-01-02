import LinearMatroid.MatrixRepair

/-! Four contractions of one ambient rank. No representation is used. -/
namespace LinearMatroid.AnchorSquare
open Freeze MaskLayers
variable {α : Type}

def link (r : Mask α → Nat) (S A B : Mask α) :=
  r (join S A) + r (join S B) - (r S + r (join S (join A B)))

def charge (r : Mask α → Nat) (S X Y : Mask α) :=
  r (join S X) + r (join S Y) - (r S + r (join S (join X Y)))

theorem eqn (r : Mask α → Nat) (sm : Submod r)
    (mono : ∀ U V, Sub U V → r U ≤ r V) (S A B : Mask α) :
    link r S A B + (r S + r (join S (join A B))) = r (join S A) + r (join S B) := by
  unfold link
  have h := sm (join S A) (join S B)
  have g := mono S (meet (join S A) (join S B)) (fun _ p => ⟨.inl p,.inl p⟩)
  rw [show join (join S A) (join S B) = join S (join A B) by
    funext x; simp only [join]; grind] at h
  omega

/-- Exact joint budget. The base context S can include prior contractions. -/
theorem balance (r : Mask α → Nat) (sm : Submod r)
    (mono : ∀ U V, Sub U V → r U ≤ r V) (S A B X Y : Mask α) :
    charge r S X Y + charge r (join S (join A B)) X Y +
      link r (join S X) A B + link r (join S Y) A B =
    charge r (join S A) X Y + charge r (join S B) X Y +
      link r S A B + link r (join S (join X Y)) A B := by
  have eq := eqn r sm mono
  have a := eq S X Y
  have b := eq (join S (join A B)) X Y
  have c := eq (join S X) A B
  have d := eq (join S Y) A B
  have e := eq (join S A) X Y
  have f := eq (join S B) X Y
  have g := eq S A B
  have h := eq (join S (join X Y)) A B
  have flip (U V : Mask α) : join (join S U) V = join (join S V) U := by
    funext x; simp only [join]; grind
  rw [flip X A, flip X B, flip X (join A B)] at c
  rw [flip Y A, flip Y B, flip Y (join A B)] at d
  rw [flip (join X Y) A, flip (join X Y) B, flip (join X Y) (join A B)] at h
  change link r S X Y + link r (join S (join A B)) X Y + _ + _ =
    link r (join S A) X Y + link r (join S B) X Y + _ + _
  omega

theorem shared (r : Mask α → Nat) (sm : Submod r)
    (mono : ∀ U V, Sub U V → r U ≤ r V) (S A B X Y : Mask α)
    (start : link r S A B = 0) (finish : link r (join S (join X Y)) A B = 0)
    (proxy : charge r (join S B) X Y = 0) :
    charge r S X Y + charge r (join S (join A B)) X Y ≤ charge r (join S A) X Y := by
  have h := balance r sm mono S A B X Y
  omega

/-- Diminishing returns on a shore X. A is the shore after deletion.
Joining C models contraction, including members already in X. -/
theorem shore (r : Mask α → Nat) (sm : Submod r)
    (mono : ∀ U V, Sub U V → r U ≤ r V) (A X C : Mask α) (sub : Sub A X) :
    r A + r (join X C) ≤ r X + r (join A C) := by
  have h := sm X (join A C)
  have a := mono A (meet X (join A C)) (fun y hy => ⟨sub y hy, .inl hy⟩)
  rw [show join X (join A C) = join X C by
    funext x; simp only [join]; have := sub x; grind] at h
  omega

/-- Charges use unnormalised ranks and a common contraction C.
x,y are the original shore ranks, a,b after deletion, u,v after
joining C, i,j after both operations. -/
theorem mixed (x y a b u v i j m p c : Nat)
    (left : a+u ≤ x+i) (right : b+v ≤ y+j)
    (del : p ≤ a+b) (con : m+c ≤ u+v) :
    (a+b-p) + (u+v-(m+c)) ≤ (x+y-m) + (i+j-(p+c)) := by omega

/-- The complementary filter ranks are precisely r(C) and r*(D). -/
theorem mixedRanks (n m p c d h : Nat) (inc : c ≤ p) (size : p+d ≤ n)
    (sub : p ≤ m) (deleted : m ≤ p+d) (proxy : h+c = p) :
    h+d-(m-c) = d+p-m ∧ n-d-h-(n-d-p) = c := by omega

end LinearMatroid.AnchorSquare
