import LinearMatroid.Cover

/-! Three modes per row for the interval matching theorem in THIRD_MODE.md. -/
namespace LinearMatroid.ThirdMode
open Classical
noncomputable section
variable {α β : Type}

/-- In one cell d is the target's own deadline and e its other position.
The list contains both types of targets. -/
structure Cell (α : Type) where
  side : α → Bool
  d : α → Nat
  e : α → Nat
  xs : List α
  full : ∀ x, x ∈ xs
  unique : ∀ x y, d x = d y → x = y
  safe : ∀ x y, side x ≠ side y → d x < e y → e x < d y
  scale : Nat
  small : ∀ x, d x < scale

namespace Cell
variable (C : Cell α)

def before (x y : α) := C.side x ≠ C.side y ∧ C.d x < C.e y

def slot (x : α) := C.xs.foldr (fun y a =>
  if C.before x y then min (C.d y) a else a) (C.d x)

theorem specs (x : α) :
    C.slot x ≤ C.d x ∧ (∀ y, C.before x y → C.slot x ≤ C.d y) ∧
    (C.slot x = C.d x ∨ ∃ y, C.before x y ∧ C.slot x = C.d y) := by
  let f := fun (y : α) (a : Nat) => if C.before x y then min (C.d y) a else a
  have aux (l : List α) :
      let a := l.foldr f (C.d x)
      a ≤ C.d x ∧ (∀ y ∈ l, C.before x y → a ≤ C.d y) ∧
      (a = C.d x ∨ ∃ y, C.before x y ∧ a = C.d y) := by
    induction l with
    | nil => simp
    | cons y ys ih =>
      simp only [List.foldr_cons, List.mem_cons] at *
      unfold f at *
      split
      · rename_i h
        refine ⟨by omega,?_,?_⟩
        · intro z hz b
          rcases hz with rfl|hz
          · omega
          · have := ih.2.1 z hz b
            omega
        · by_cases t : C.d y ≤ ys.foldr (fun z a =>
              if C.before x z then min (C.d z) a else a) (C.d x)
          · exact .inr ⟨y,h,Nat.min_eq_left t⟩
          · rw [Nat.min_eq_right (Nat.le_of_not_le t)]
            exact ih.2.2
      · grind
  exact ⟨(aux C.xs).1,fun y => (aux C.xs).2.1 y (C.full y),(aux C.xs).2.2⟩

theorem lower (x : α) : C.slot x = C.d x ∨ C.e x < C.slot x := by
  rcases (C.specs x).2.2 with h|⟨y,h,r⟩
  · exact .inl h
  · exact .inr (r.symm ▸ C.safe x y h.1 h.2 : C.e x < C.slot x)

def offset (x : α) := if C.slot x = C.d x then C.scale else C.d x
def time (x : α) := C.slot x * (C.scale+1) + C.offset x

theorem bounds (x : α) : min (C.d x) (C.e x) * (C.scale+1) + C.scale ≤ C.time x ∧
    C.time x ≤ C.d x * (C.scale+1) + C.scale := by
  have a := (C.specs x).1
  have b := C.small x
  have c := C.lower x
  unfold time offset
  split
  · rename_i h
    rw [h]
    exact ⟨Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _,by omega⟩
  · have l := Nat.mul_le_mul_right (C.scale+1)
      (show min (C.d x) (C.e x) + 1 ≤ C.slot x by omega)
    rw [Nat.succ_mul] at l
    have := Nat.mul_le_mul_right (C.scale+1) a
    omega

theorem strict (x y : α) (h : C.slot x < C.slot y ∨
    (C.slot x = C.slot y ∧ C.offset x < C.offset y)) : C.time x < C.time y := by
  unfold time
  rcases h with h|⟨h,g⟩
  · have a := Nat.mul_le_mul_right (C.scale+1) (show C.slot x+1 ≤ C.slot y from h)
    rw [Nat.succ_mul] at a
    have b : C.offset x ≤ C.scale := by unfold offset; split <;> have := C.small x <;> omega
    omega
  · rw [h]; omega

theorem precedes (x y : α)
    (rel : (C.side x = C.side y ∧ C.d x < C.d y) ∨ C.before x y) :
    C.time x < C.time y := by
  apply C.strict
  have a := (C.specs x).1
  have b := C.small x
  rcases rel with ⟨s,l⟩|h
  · rcases (C.specs y).2.2 with t|⟨z,h,t⟩
    · omega
    · have m := (C.specs x).2.1 z ⟨by rw [s]; exact h.1, Nat.lt_trans l h.2⟩
      have ne : C.slot x ≠ C.d x ∨ C.slot x ≠ C.slot y := by
        by_cases eq : C.d x = C.d z
        · have := C.unique x z eq
          have := h.1
          grind
        · omega
      unfold offset
      split <;> split <;> omega
  · have m := (C.specs x).2.1 y h
    rcases (C.specs y).2.2 with t|⟨z,g,t⟩
    · have ne : C.d x ≠ C.d y := fun eq => h.1 (congrArg C.side (C.unique x y eq))
      unfold offset
      split <;> omega
    · have v := C.safe y z g.1 g.2
      have := h.2
      omega
end Cell

/-- Holding the other rows fixed, external competitors keep their times.
Inside the cell a target keeps every label it used to precede. -/
theorem preserve (M : Rank α) (x : α) (old new : α → Nat)
    (cell : Mask α) (fixed : ∀ y, ¬ cell y → new y = old y)
    (early : new x ≤ old x)
    (inside : ∀ y, cell y → old x ≤ old y → new x ≤ new y)
    (win : M.r (fun y => old y < old x) < M.r (add x (fun y => old y < old x))) :
    M.r (fun y => new y < new x) < M.r (add x (fun y => new y < new x)) := by
  apply Rank.smaller _ win
  intro y h
  change new y < new x at h
  change old y < old x
  by_cases c : cell y
  · exact Nat.lt_of_not_ge fun a => Nat.not_le_of_lt h (inside y c a)
  · rw [fixed y c] at h
    omega

inductive Mode where
  | p | q | mix
  deriving DecidableEq
open Mode

def set (R : β → Mode) (b : β) (v : Mode) := fun c => if c = b then v else R c

def mass : List β → ((β → Mode) → Nat) → Nat
  | [], f => f (fun _ => p)
  | b::bs, f => mass bs (fun R => f (set R b p)) +
      mass bs (fun R => f (set R b q)) + mass bs (fun R => f (set R b mix))

theorem linear (bs : List β) (f g : (β → Mode) → Nat) :
    mass bs (fun R => f R + g R) = mass bs f + mass bs g := by
  induction bs generalizing f g with
  | nil => rfl
  | cons b bs ih => simp only [mass,ih]; omega

theorem mono (bs : List β) (f g : (β → Mode) → Nat)
    (h : ∀ R, f R ≤ g R) : mass bs f ≤ mass bs g := by
  induction bs generalizing f g with
  | nil => exact h _
  | cons b bs ih =>
    exact Nat.add_le_add (Nat.add_le_add (ih _ _ (fun _ => h _)) (ih _ _ (fun _ => h _)))
      (ih _ _ (fun _ => h _))

theorem constant (bs : List β) (n : Nat) :
    mass bs (fun _ => n) = 3^bs.length * n := by
  induction bs with
  | nil => simp [mass]
  | cons b bs ih =>
    simp only [mass,ih,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_right_comm]; omega

/-- Sum a single-coordinate inequality over every row assignment. -/
theorem average (bs : List β) (b : β) (mem : b ∈ bs)
    (f : (β → Mode) → Nat) (n : Nat)
    (h : ∀ R, n ≤ f (set R b p) + f (set R b q) + f (set R b mix)) :
    3^bs.length * n ≤ 3 * mass bs f := by
  induction bs generalizing f with
  | nil => simp at mem
  | cons c bs ih =>
    by_cases eq : c = b
    · subst c
      have a := mono bs _ _ h
      rw [constant,linear,linear] at a
      simp only [mass,List.length_cons,Nat.pow_succ]
      rw [Nat.mul_right_comm]; omega
    · have h' := (List.mem_cons.mp mem).resolve_left (Ne.symm eq)
      have a (v : Mode) := ih h' (fun R => f (set R c v)) (by
        intro R
        have comm (u : Mode) : set (set R b u) c v = set (set R c v) b u := by
          funext i; unfold set; split <;> split <;> grind
        simp only [comm]; exact h _)
      have := a p
      have := a q
      have := a mix
      simp only [mass,List.length_cons,Nat.pow_succ]
      rw [Nat.mul_right_comm]; omega

/-- One ticket for each X or Y label and an extra ticket for a target.
A missing native winner can void both tickets. -/
def bit (a : Prop) : Nat := if a then 1 else 0

theorem tickets (P Q R target : Prop) (native : Mode) (g : native ≠ mix)
    (transfer : target → (if native = p then P else Q) → R) :
    1 + bit target ≤ (bit P + 2*bit (native = p ∧ ¬P)) +
      (bit Q + 2*bit (native = q ∧ ¬Q)) + bit R := by
  cases native <;> simp_all [bit] <;> grind

def score (xs : List α) (f : α → (β → Mode) → Nat) (R : β → Mode) :=
  (xs.map fun x => f x R).sum

theorem total (bs : List β) (xs : List α) (row : α → β)
    (f : α → (β → Mode) → Nat) (target : Mask α)
    (full : ∀ x ∈ xs, row x ∈ bs)
    (pay : ∀ x ∈ xs, ∀ R, 1 + bit (target x) ≤
      f x (set R (row x) p) + f x (set R (row x) q) + f x (set R (row x) mix)) :
    3^bs.length * (xs.length + (xs.map fun x => bit (target x)).sum) ≤
      3 * mass bs (score xs f) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := average bs (row x) (full x (by simp)) (f x) _ (pay x (by simp))
    have b := ih (fun y h => full y (by simp [h])) (fun y h => pay y (by simp [h]))
    have eq : score (x::xs) f = fun R => f x R + score xs f R := by
      funext R; simp [score]
    rw [eq,linear]
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_one] at *
    omega

theorem deficiency (bs : List β) (xs : List α) (row : α → β)
    (f : α → (β → Mode) → Nat) (target : Mask α)
    (full : ∀ x ∈ xs, row x ∈ bs)
    (pay : ∀ x ∈ xs, ∀ R, 1 + bit (target x) ≤
      f x (set R (row x) p) + f x (set R (row x) q) + f x (set R (row x) mix))
    (n w : Nat) (len : xs.length = 2*n)
    (budget : ∀ R, score xs f R ≤ n+2*w) :
    (xs.map fun x => bit (target x)).sum ≤ n+6*w := by
  have a := total bs xs row f target full pay
  have b := mono bs _ _ budget
  rw [constant] at b
  have c := Nat.le_trans a (Nat.mul_le_mul_left 3 b)
  rw [Nat.mul_left_comm 3] at c
  have := Nat.le_of_mul_le_mul_left c (Nat.pow_pos (by decide : 0 < 3))
  omega

/-- At a rank-split leaf a,b bound the two directional errors.
Apply the score inequality in both orientations to the same rectangle. -/
theorem leaf (x y a b targets : Nat)
    (first : x+y+targets ≤ 3*y+6*a+2*b)
    (second : x+y+targets ≤ 3*x+6*b+2*a) :
    2*targets ≤ x+y+8*(a+b) := by omega

/-- Summed leaf bounds and the rank-split telescoping inequality. -/
theorem tree (d k price defect matched : Nat)
    (split : defect ≤ k+2*price)
    (leaves : 2*d ≤ k+2*matched+8*defect) :
    d ≤ matched + (9*k)/2 + 8*price := by omega

/-- Instead of integrating the extra missing native labels one can
omit them from the ticket list outright. -/
theorem omitted (x y a b targets omittedCount keptTargets : Nat)
    (small : omittedCount ≤ b) (size : omittedCount ≤ x+y)
    (kept : targets ≤ keptTargets + omittedCount)
    (count : x+y-omittedCount + keptTargets ≤ 3*(y+2*a)) :
    x+y+targets ≤ 3*y+6*a+2*b := by omega

end
end LinearMatroid.ThirdMode
