import LinearMatroid.LayoutSlack

/-! A saturated gap permanently protects surviving prefix winners. -/
namespace LinearMatroid.RetireCut
open Classical LocalOrder LayoutSlack
noncomputable section
variable {α : Type}

theorem strictTally {P Q : α → List α → Prop} {xs : List α}
    (sub : ∀ x t, P x t → Q x t) {x : α} {t : List α}
    (atX : ∃ a, xs = a ++ x::t) (q : Q x t) (p : ¬ P x t) :
    tally P xs < tally Q xs := by
  apply Nat.lt_of_not_ge
  intro le
  exact p ((exact_at (fun y u _ => sub y u) le x t atX).mpr q)

def lost (M : Rank α) (X Y : Mask α) (x : α) (t : List α) :=
  pick M (fun _ => False) X x t ∧ ¬ pick M (fun _ => False) Y x t

theorem keep {M : Rank α} {X Y : Mask α} (xy : Sub X Y) {x : α}
    (hx : X x) {t : List α} (w : pick M (fun _ => False) Y x t) :
    pick M (fun _ => False) X x t :=
  ⟨hx,Rank.smaller (fun y h => Or.imp id (fun s => ⟨s.1,xy y s.2⟩) h) w.2⟩

/-- Every current winner in X that will eventually disappear costs
one more than the number already lost from the original prefix basis. -/
theorem extraLoss {M : Rank α} {xs : List α} (full : ∀ x, x ∈ xs)
    {X Y D : Mask α} (xy : Sub X Y) (yd : Sub Y D)
    {x : α} {t : List α} (atX : ∃ a, xs = a ++ x::t) (hx : X x)
    (w : pick M (fun _ => False) Y x t) (l : ¬ pick M (fun _ => False) D x t) :
    tally (lost M X Y) xs < deficit M xs (fun _ => False) X D := by
  rw [← additions M xs full (fun _ h => False.elim h) (fun z h => yd z (xy z h))]
  apply strictTally _ atX ⟨keep xy hx w,l⟩ (fun a => a.2 w)
  intro z u h
  exact ⟨h.1,fun v => h.2 (keep yd (xy z h.1.1) v)⟩

/-- After the first replacement at a width-one cut, no other earlier
winner can be displaced, even by the entire remaining suffix. -/
theorem retire {M : Rank α} {xs : List α} (full : ∀ x, x ∈ xs)
    {X Y D : Mask α} (xy : Sub X Y) (yd : Sub Y D)
    (small : deficit M xs (fun _ => False) X D ≤ 1)
    {b : α} {u : List α} (atB : ∃ a, xs = a ++ b::u) (dropped : lost M X Y b u)
    {x : α} {t : List α} (atX : ∃ a, xs = a ++ x::t) (hx : X x)
    (w : pick M (fun _ => False) Y x t) : pick M (fun _ => False) D x t := by
  apply Classical.byContradiction
  intro l
  have a := extraLoss full xy yd atX hx w l
  have bpos := strictTally (P := fun _ _ => False) (fun _ _ h => h.elim) atB dropped id
  omega

/-- Earlier replacements since the victim entered the stream witness
overlap with its arc. A bound in replacement count limits gap depth. -/
theorem overlap (first last k : Nat) (ordered : first ≤ last)
    (short : last - first < k) : last + 1 ≤ first + k := by omega

/-- Summing the last k epoch lengths costs at most k times total length.
Each prefix of the list of reversed lengths represents one lookback. -/
def bill (k : Nat) : List Nat → Nat
  | [] => 0
  | g :: gs => ((g :: gs).take k).sum + bill k gs

theorem nextBill (k : Nat) (gs : List Nat) :
    bill (k+1) gs = gs.sum + bill k gs.tail := by
  induction gs with
  | nil => simp [bill]
  | cons a l ih =>
    rw [bill,List.take_succ_cons,List.sum_cons,ih]
    cases l with
    | nil => simp [bill]
    | cons b l =>
      simp only [List.tail_cons,List.sum_cons,bill]
      omega

theorem amortise (k : Nat) (gs : List Nat) : bill k gs ≤ k * gs.sum := by
  induction k generalizing gs with
  | zero =>
    induction gs with
    | nil => simp [bill]
    | cons g gs ih => simp [bill] at *; omega
  | succ k ih =>
    rw [nextBill,Nat.succ_mul]
    have sub : gs.tail.sum ≤ gs.sum := by cases gs <;> simp
    have := Nat.mul_le_mul_left k sub
    have := ih gs.tail
    omega

end
end LinearMatroid.RetireCut
