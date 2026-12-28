import LinearMatroid.Freeze

/-! The entire rank table left on a packet changes at most lambda times
as the other packets enter, in any order. -/
namespace LinearMatroid.PacketContext
open Freeze Classical
noncomputable section
variable {α : Type}

def gain (M : Rank α) (A X : Mask α) := M.r (join A X) - M.r A

def table (M : Rank α) (A C : Mask α) : Mask α → Nat :=
  fun X => gain M A (fun x => C x ∧ X x)

variable (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
include xs full

theorem down {A B : Mask α} (h : Sub A B) (X : Mask α) :
    gain M B X ≤ gain M A X := by
  have := dr M xs full h X
  unfold gain
  omega

private theorem mono (P Y : Mask α) : M.r P ≤ M.r (join P Y) := by
    have d := dr M xs full (A := P) (B := join P Y)
      (fun _ hx => Or.inl hx) (join P Y)
    rw [show join (join P Y) (join P Y) = join P Y by funext x; simp [join],
        show join P (join P Y) = join P Y by funext x; simp [join]] at d
    omega

/-- The drop on a subset is at most the drop on the whole packet. -/
theorem nested {A B X C : Mask α} (h : Sub A B) (s : Sub X C) :
    gain M A X + gain M B C ≤ gain M B X + gain M A C := by
  have top := dr M xs full (A := join A X) (B := join B X)
    (fun x hx => Or.imp (h x) id hx) C
  have eq (P : Mask α) : join (join P X) C = join P C := by
    funext x
    have := s x
    simp only [join]
    grind
  rw [eq, eq] at top
  have := mono M xs full A X
  have := mono M xs full B X
  have := mono M xs full A C
  have := mono M xs full B C
  unfold gain
  omega

theorem equal {A B C : Mask α} (h : Sub A B)
    (e : gain M A C = gain M B C) : table M A C = table M B C := by
  funext X
  have u := nested M xs full h (C := C) (X := fun x => C x ∧ X x) (fun _ hx => hx.1)
  have v := down M xs full h (fun x => C x ∧ X x)
  unfold table
  omega

omit xs full in
def changes (C A : Mask α) : List (Mask α) → Nat
  | [] => 0
  | B :: bs => (if table M A C = table M (join A B) C then 0 else 1) +
      changes C (join A B) bs

theorem budget (C A : Mask α) (bs : List (Mask α)) :
    changes M C A bs + gain M (bs.foldl join A) C ≤ gain M A C := by
  induction bs generalizing A with
  | nil => simp [changes]
  | cons B bs ih =>
    have lower := ih (join A B)
    have h : Sub A (join A B) := fun _ hx => Or.inl hx
    have := down M xs full h C
    simp only [changes,List.foldl_cons]
    split
    · omega
    · next ne =>
      have := mt (equal M xs full h (C := C)) ne
      omega

end
end LinearMatroid.PacketContext

namespace LinearMatroid.PacketContext
open Freeze Classical
noncomputable section
variable {α : Type}

/-- How many of the other packets receive different entire minors
when J is moved from last to first? -/
def affected (M : Rank α) (J A : Mask α) : List (Mask α) → Nat
  | [] => 0
  | B :: bs => (if table M A B = table M (join A J) B then 0 else 1) +
      affected M J (join A B) bs

theorem move (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (J A : Mask α) (bs : List (Mask α)) :
    affected M J A bs + gain M (bs.foldl join A) J ≤ gain M A J := by
  induction bs generalizing A with
  | nil => simp [affected]
  | cons B bs ih =>
    have lower := ih (join A B)
    have h : Sub A (join A B) := fun _ hx => Or.inl hx
    have := down M xs full h J
    have transfer (e : gain M A J = gain M (join A B) J) :
        table M A B = table M (join A J) B := by
      apply equal M xs full (B := join A J) (fun _ hx => Or.inl hx)
      have := mono M xs full A J
      have := mono M xs full (join A B) J
      unfold gain at *
      rw [show join (join A J) B = join (join A B) J by
          funext x; simp only [join, or_left_comm, or_comm]]
      omega
    simp only [affected,List.foldl_cons]
    split
    · omega
    · next ne =>
      have := mt transfer ne
      omega

end
end LinearMatroid.PacketContext
