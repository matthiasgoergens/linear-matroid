import Std

/-! Partial prediction of leaves. A strategy can decline any bet.
See FRACTIONAL_REPLAY.md. -/
namespace LinearMatroid.FractionalReplay

inductive Tree where
  | leaf
  | fork (left right : Tree)

def leaves : Tree → Nat
  | .leaf => 1
  | .fork l r => leaves l + leaves r

theorem positive (t : Tree) : 0 < (leaves t : Rat) := by
  induction t with
  | leaf => simp [leaves]; decide
  | fork l r hl hr => simp [leaves]; grind

/-- The newest branch is first. None means abstain. -/
abbrev Expert := List Bool → Option Bool

def factor (a : Option Bool) (b : Bool) (n k : Rat) : Rat :=
  match a with
  | none => 1
  | some v => if v = b then n / k else 0

theorem fair (a : Option Bool) (l r : Rat) (hl : 0 < l) (hr : 0 < r) :
    l * factor a false (l+r) l + r * factor a true (l+r) r = l+r := by
  have el := Rat.div_mul_cancel (a := l+r) (by grind : l ≠ 0)
  have er := Rat.div_mul_cancel (a := l+r) (by grind : r ≠ 0)
  cases a with
  | none => simp [factor]
  | some v => cases v <;> simp [factor] <;> grind

def step (p : List Bool) (b : Bool) (n k : Rat) (w : Expert → Rat) (e : Expert) :=
  w e * factor (e p) b n k

def mass (es : List Expert) (w : Expert → Rat) := (es.map w).sum

theorem conserve (es : List Expert) (p : List Bool) (w : Expert → Rat)
    (l r : Rat) (hl : 0 < l) (hr : 0 < r) :
    l * mass es (step p false (l+r) l w) + r * mass es (step p true (l+r) r w) =
    (l+r) * mass es w := by
  induction es with
  | nil => simp [mass]; grind
  | cons e es ih =>
    have h := congrArg (fun z => w e * z) (fair (e p) l r hl hr)
    simp only [mass,List.map_cons,List.sum_cons,step] at *
    grind

/-- Every leaf has some successful expert, possibly a different one. -/
def Covered (es : List Expert) (a : Rat) (p : List Bool) (w : Expert → Rat) :
    Tree → Prop
  | .leaf => ∃ e ∈ es, a ≤ w e
  | .fork l r =>
    Covered es a (false::p) (step p false (leaves l + (leaves r : Rat)) (leaves l) w) l ∧
    Covered es a (true::p) (step p true (leaves l + (leaves r : Rat)) (leaves r) w) r

theorem safe (p : List Bool) (b : Bool) (n k : Rat) (hn : 0 < n) (hk : 0 < k)
    (w : Expert → Rat) (hw : ∀ e, 0 ≤ w e) (e : Expert) :
    0 ≤ step p b n k w e := by
  apply Rat.mul_nonneg (hw e)
  have eq := Rat.div_mul_cancel (a := n) (by grind : k ≠ 0)
  have h : 0 ≤ n/k := Rat.le_of_mul_le_mul_left (by grind) hk
  unfold factor
  split <;> grind

theorem bound (es : List Expert) (a : Rat) (p : List Bool) (w : Expert → Rat)
    (t : Tree) (hw : ∀ e, 0 ≤ w e) (h : Covered es a p w t) : a ≤ mass es w := by
  induction t generalizing p w with
  | leaf =>
    obtain ⟨e,mem,le⟩ := h
    suffices w e ≤ mass es w by grind
    clear le
    have nn (xs : List Expert) : 0 ≤ mass xs w := by
      induction xs <;> simp only [mass,List.map_nil,List.map_cons,List.sum_nil,List.sum_cons] at * <;> grind
    induction es with
    | nil => simp at mem
    | cons x xs ih =>
      have := nn xs
      have eq : mass (x::xs) w = w x + mass xs w := by simp [mass]
      grind
  | fork l r il ir =>
    obtain ⟨hl,hr⟩ := h
    have pl := positive l
    have pr := positive r
    have left := Rat.mul_le_mul_of_nonneg_left
      (il _ _ (safe _ _ _ _ (by grind) pl _ hw) hl) (by grind : 0 ≤ (leaves l : Rat))
    have right := Rat.mul_le_mul_of_nonneg_left
      (ir _ _ (safe _ _ _ _ (by grind) pr _ hw) hr) (by grind : 0 ≤ (leaves r : Rat))
    have eq := conserve es p w _ _ pl pr
    exact Rat.le_of_mul_le_mul_left (by grind) (by grind : 0 < (leaves l : Rat) + leaves r)

theorem count (es : List Expert) (a : Rat) (t : Tree)
    (h : Covered es a [] (fun _ => 1) t) (half : (leaves t : Rat) ≤ a*a) (ha : 0 ≤ a) :
    (leaves t : Rat) ≤ (es.length : Rat) * es.length := by
  have le := bound es a _ _ t (by intro; decide) h
  have eq : mass es (fun _ => 1) = (es.length : Rat) := by
    clear h le
    induction es <;> simp [mass] at * <;> grind
  rw [eq] at le
  have := Rat.mul_nonneg (show 0 ≤ (es.length : Rat)-a by grind)
    (show 0 ≤ (es.length : Rat)+a by grind)
  grind

section
variable {ι : Type} [DecidableEq ι]

/-- The history determines the next pooled stream. Work on the
subsequence after skipping implied tests and unpredicted positions. -/
def toggles (next : List Bool → ι) (p : List Bool) (state : ι → Bool) :
    List Bool → List Bool
  | [] => []
  | b::bs =>
    let i := next p
    (state i != b) :: toggles next (b::p) (fun j => if j = i then b else state j) bs

def decode (next : List Bool → ι) (p : List Bool) (state : ι → Bool) :
    List Bool → List Bool
  | [] => []
  | m::ms =>
    let i := next p
    let b := state i != m
    b :: decode next (b::p) (fun j => if j = i then b else state j) ms

theorem recover (next : List Bool → ι) (p : List Bool) (state : ι → Bool)
    (bs : List Bool) : decode next p state (toggles next p state bs) = bs := by
  induction bs generalizing p state with
  | nil => rfl
  | cons b bs ih =>
    have eq : (state (next p) != (state (next p) != b)) = b := by
      cases state (next p) <;> cases b <;> rfl
    simp only [toggles, decode, eq, ih]

end
end LinearMatroid.FractionalReplay
