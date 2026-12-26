import LinearMatroid.SampleCut

/-! Coin coupling in BATCH_CELLS.md. Only within-part predecessors
are observable by each of the two local predictors. -/
namespace LinearMatroid.BatchCells
open Classical SampleCut
noncomputable section
variable {α β γ : Type}

def pred (row : α → β) (part : α → γ) (before : α → Mask α)
    (batch : Mask α) (b : α) (R : Mask β) : Mask α :=
  fun y => part y = part b ∧ (before b y ∨ (batch y ∧ R (row y)))

structure Test (α β γ : Type) where
  row : α → β
  col : α → γ
  before : α → Mask α
  batch : Mask α
  left : α → Mask α → Prop
  right : α → Mask α → Prop

variable (t : Test α β γ)

def leftBit (b : α) (R : Mask β) :=
  t.left b (pred t.row t.row t.before t.batch b R)

def rightBit (b : α) (R : Mask β) :=
  t.right b (pred t.row t.col t.before t.batch b R)

def Good (b : α) :=
  leftBit t b (fun _ => False) ∧ ¬ leftBit t b (fun _ => True) ∧
  ∀ y, t.batch y → t.row y = t.row b → t.col y = t.col b → t.before b y

theorem rowBit {b : α} (h : Good t b) (R : Mask β) :
    leftBit t b R ↔ ¬ R (t.row b) := by
  by_cases a : R (t.row b)
  · have e : pred t.row t.row t.before t.batch b R =
        pred t.row t.row t.before t.batch b (fun _ => True) := by
      funext y; simp only [pred]; grind
    unfold leftBit
    rw [e]
    exact iff_of_false h.2.1 (not_not.mpr a)
  · have e : pred t.row t.row t.before t.batch b R =
        pred t.row t.row t.before t.batch b (fun _ => False) := by
      funext y; simp only [pred]; grind
    unfold leftBit
    rw [e]
    exact iff_of_true h.1 a

theorem colBit {b : α} (h : Good t b) (R : Mask β) :
    rightBit t b (SampleCut.flip (t.row b) R) = rightBit t b R := by
  unfold rightBit
  congr 1
  funext y
  have := h.2.2 y
  simp only [pred,SampleCut.flip]
  split <;> grind

def err (b : α) (R : Mask β) := if leftBit t b R ↔ rightBit t b R then 0 else 1

theorem pair {b : α} (h : Good t b) (R : Mask β) :
    err t b R + err t b (SampleCut.flip (t.row b) R) = 1 := by
  simp only [err,colBit t h,rowBit t h,SampleCut.flip]
  grind

def bill (bs : List α) (R : Mask β) := (bs.map (fun b => err t b R)).sum

theorem twice (cs : List β) (bs : List α) (full : ∀ b ∈ bs, t.row b ∈ cs)
    (h : ∀ b ∈ bs, Good t b) :
    mass cs (fun _ => bs.length) = mass cs (bill t bs) + mass cs (bill t bs) := by
  induction bs with
  | nil =>
    have z : mass cs (fun _ => 0) = 0 := by
      clear full h
      induction cs with
      | nil => rfl
      | cons _ _ ih => simp [mass,ih]
    rw [show bill t [] = fun _ => 0 by rfl]; simp [z]
  | cons b bs ih =>
    have a := ih (fun x u => full x (by simp [u])) (fun x u => h x (by simp [u]))
    have e : (fun _ : Mask β => 1) =
        (fun R => err t b R + err t b (SampleCut.flip (t.row b) R)) := by
      funext R; exact (pair t (h b (by simp)) R).symm
    have s : mass cs (fun _ => 1) = mass cs (err t b) + mass cs (err t b) := by
      rw [e,linear,symmetry cs _ (full b (by simp)) (err t b)]
    rw [List.length_cons,linear]
    rw [show bill t (b::bs) = fun R => err t b R + bill t bs R by rfl,linear]
    omega

theorem bound (cs : List β) (bs : List α) (full : ∀ b ∈ bs, t.row b ∈ cs)
    (h : ∀ b ∈ bs, Good t b) (k : Nat) (cap : ∀ R, bill t bs R ≤ k) :
    bs.length ≤ 2*k := by
  have le (ds : List β) (f : Mask β → Nat) (u : ∀ R, f R ≤ k) :
      mass ds f ≤ mass ds (fun _ => k) := by
    induction ds generalizing f with
    | nil => exact u _
    | cons c ds ih =>
      simp only [mass]
      exact Nat.add_le_add (ih f u) (ih _ (fun R => u _))
  have m (ds : List β) (v : Nat) : mass ds (fun _ => v) = 2^ds.length * v := by
    induction ds with
    | nil => simp [mass]
    | cons c ds ih => simp only [mass,List.length_cons,ih,Nat.pow_succ]; rw [Nat.mul_right_comm]; omega
  have a := twice t cs bs full h
  have v := le cs _ cap
  rw [m] at a v
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := cs.length) (by decide : 0 < 2))
  rw [Nat.two_mul k,Nat.mul_add]
  omega

theorem hall (d x y k n : Nat) (hy : x+y ≤ d + 2*k*(n+1) + k*n) :
    x+y+k ≤ d+3*k*(n+1) := by
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *
  omega

end
end LinearMatroid.BatchCells
