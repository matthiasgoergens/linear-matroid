import LinearMatroid.Cover

/-! Tail domination when replacing a shared sample coin by two private ones.
A mask lists the witnesses using a coin. Missing coins cost one each. -/
namespace LinearMatroid.PrivateCoins
open Classical
noncomputable section
variable {α : Type}

def hit (D A : Mask α) : Nat := if ∃ x, D x ∧ A x then 1 else 0

def cost (ds : List (Mask α)) (A : Mask α) := (ds.map (fun d => hit d A)).sum

def count (rs : List α) (A : Mask α) := (rs.filter (fun x => decide (A x))).length

def union (D E : Mask α) : Mask α := fun x => D x ∨ E x
def inter (D E : Mask α) : Mask α := fun x => D x ∧ E x

theorem uncross (ds : List (Mask α)) (A B : Mask α) :
    cost ds (inter A B) + cost ds (union A B) ≤ cost ds A + cost ds B := by
  induction ds with
  | nil => simp [cost]
  | cons d ds ih =>
    have step : hit d (inter A B) + hit d (union A B) ≤ hit d A + hit d B := by
      have h : (∃ x, d x ∧ union A B x) ↔ (∃ x, d x ∧ A x) ∨ (∃ x, d x ∧ B x) := by
        simp only [union,and_or_left,exists_or]
      have g : (∃ x, d x ∧ inter A B x) → (∃ x, d x ∧ A x) ∧ (∃ x, d x ∧ B x) := by
        rintro ⟨x,h,u,v⟩
        exact ⟨⟨x,h,u⟩,⟨x,h,v⟩⟩
      unfold hit
      split <;> split <;> split <;> split <;> simp_all
    simp only [cost,List.map_cons,List.sum_cons] at *
    omega

theorem modular (rs : List α) (A B : Mask α) :
    count rs (inter A B) + count rs (union A B) = count rs A + count rs B := by
  induction rs with
  | nil => simp [count]
  | cons x rs ih =>
    by_cases a : A x <;> by_cases b : B x <;>
      simp [count,inter,union,a,b] at * <;> omega

def reaches (rs : List α) (t : Nat) (ds : List (Mask α)) :=
  ∃ A, t + cost ds A ≤ count rs A

variable (rs : List α) (t : Nat) (ds : List (Mask α)) (D E : Mask α)

theorem both (a : reaches rs t (D :: ds)) (b : reaches rs t (E :: ds)) :
    reaches rs t (union D E :: ds) := by
  apply Classical.byContradiction
  intro h
  obtain ⟨A,ha⟩ := a
  obtain ⟨B,hb⟩ := b
  have c (P : Mask α) : count rs P < t + hit (union D E) P + cost ds P := by
    apply Classical.byContradiction
    intro hh
    apply h
    refine ⟨P,?_⟩
    simp only [cost,List.map_cons,List.sum_cons] at *
    omega
  have a' := c A
  have b' := c B
  have i := c (inter A B)
  have u := c (union A B)
  have z := uncross ds A B
  have w := modular rs A B
  have step (P : Mask α) : hit (union D E) P ≤ 1 := by unfold hit; split <;> omega
  have ha' : t + hit D A + cost ds A ≤ count rs A := by
    simp only [cost,List.map_cons,List.sum_cons] at ha ⊢
    omega
  have hb' : t + hit E B + cost ds B ≤ count rs B := by
    simp only [cost,List.map_cons,List.sum_cons] at hb ⊢
    omega
  have da : hit D A = 0 := by have := step A; omega
  have eb : hit E B = 0 := by have := step B; omega
  have zero : hit (union D E) (inter A B) = 0 := by
    unfold hit at da eb ⊢
    split
    · rename_i g
      obtain ⟨x,hx,ax,bx⟩ := g
      rcases hx with hx | hx
      · rw [ite_eq_left ⟨x,hx,ax⟩] at da; contradiction
      · rw [ite_eq_left ⟨x,hx,bx⟩] at eb; contradiction
    rfl
  have := step (union A B)
  omega

def flag (ds : List (Mask α)) : Rat := if reaches rs t ds then 1 else 0

theorem splitCoin (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1) :
    p*(p*flag rs t ds + (1-p)*flag rs t (D::ds)) +
    (1-p)*(p*flag rs t (E::ds) + (1-p)*flag rs t (D::E::ds)) ≤
    p*flag rs t ds + (1-p)*flag rs t (union D E::ds) := by
  have h := both rs t ds D E
  have a (F : Mask α) : reaches rs t (F :: ds) → reaches rs t ds := by
    rintro ⟨A,ha⟩
    refine ⟨A,?_⟩
    simp only [cost,List.map_cons,List.sum_cons] at ha ⊢
    omega
  have b : reaches rs t (D::E::ds) → reaches rs t (union D E::ds) := by
    rintro ⟨A,ha⟩
    refine ⟨A,?_⟩
    have : hit (union D E) A ≤ hit D A + hit E A := by
      have g : (∃ x, union D E x ∧ A x) ↔ (∃ x, D x ∧ A x) ∨ (∃ x, E x ∧ A x) := by
        simp only [union,or_and_right,exists_or]
      unfold hit
      split <;> split <;> split <;> simp_all
    simp only [cost,List.map_cons,List.sum_cons] at ha ⊢
    omega
  have d := a D
  have e := a E
  have u := a (union D E)
  have l : 0 ≤ flag rs t ds + flag rs t (union D E::ds) -
      flag rs t (D::ds) - flag rs t (E::ds) := by unfold flag; grind
  have r : 0 ≤ flag rs t (union D E::ds) - flag rs t (D::E::ds) := by unfold flag; grind
  have q : 0 ≤ 1-p := by grind
  have x := Rat.mul_nonneg (Rat.mul_nonneg lo q) l
  have y := Rat.mul_nonneg (Rat.mul_nonneg q q) r
  grind

def prob (p : Rat) : List (Mask α) → List (Mask α) → Rat
  | [], missing => flag rs t missing
  | d :: rest, missing =>
    p * prob p rest missing + (1-p) * prob p rest (d::missing)

private theorem swapFlag (ds : List (Mask α)) (A B : Mask α) :
    flag rs t (A::B::ds) = flag rs t (B::A::ds) := by
  simp only [flag,reaches,cost,List.map_cons,List.sum_cons]
  simp only [Nat.add_left_comm (hit A _) (hit B _)]

private theorem swapProb (p : Rat) (rest : List (Mask α)) (ds : List (Mask α))
    (A B : Mask α) (zs : List (Mask α)) :
      prob rs t p rest (zs ++ A::B::ds) = prob rs t p rest (zs ++ B::A::ds) := by
  revert zs
  induction rest with
  | nil =>
    intro zs
    simp only [prob,flag,reaches,cost,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    simp only [Nat.add_left_comm (hit A _) (hit B _)]
  | cons d rest ih =>
    intro zs
    rw [prob,prob,ih zs]
    rw [show prob rs t p rest (d :: (zs ++ A::B::ds)) =
        prob rs t p rest (d :: (zs ++ B::A::ds)) from ih (d::zs)]

theorem averageSplit (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1)
    (pre post : List (Mask α)) (missing : List (Mask α)) :
    prob rs t p (pre ++ D::E::post) missing ≤
    prob rs t p (pre ++ union D E::post) missing := by
  have q : 0 ≤ 1-p := by grind
  induction pre generalizing missing with
  | cons d pre ih =>
    simp only [List.cons_append,prob]
    have := Rat.mul_le_mul_of_nonneg_left (ih missing) lo
    have := Rat.mul_le_mul_of_nonneg_left (ih (d::missing)) q
    grind
  | nil =>
    simp only [List.nil_append]
    induction post generalizing missing with
    | nil =>
      have h := splitCoin rs t missing D E p lo hi
      simp only [prob]
      rw [swapFlag rs t missing E D]
      grind
    | cons d post ih =>
      have a := Rat.mul_le_mul_of_nonneg_left (ih missing) lo
      have b := Rat.mul_le_mul_of_nonneg_left (ih (d::missing)) q
      simp only [prob] at a b ⊢
      have z := swapProb rs t p post missing d D [E]
      have x := swapProb rs t p post missing d E []
      have y := swapProb rs t p post missing d D []
      have w := swapProb rs t p post missing d (union D E) []
      simp only [List.cons_append,List.nil_append] at x y z w
      have k := swapProb rs t p post (D::missing) d E []
      simp only [List.nil_append] at k
      grind

end
end LinearMatroid.PrivateCoins
