import LinearMatroid.Cover

/-! Slot prediction by averaging a rank increment over all future subsets.
Averages are scaled by 2^length. No order or weight computations inside
the forecast. -/
namespace LinearMatroid.PrefixForecast
open Classical
noncomputable section
variable {α : Type}

def total (M : Rank α) (P : Mask α) : List α → Nat
  | [] => M.r P
  | x::t => total M P t + total M (add x P) t

theorem increment (M : Rank α) (x : α) (t : List α) (P : Mask α) :
    total M P t ≤ total M (add x P) t ∧
    total M (add x P) t ≤ total M P t + 2^t.length := by
  induction t generalizing P with
  | nil => simpa [total] using M.step x P
  | cons y t ih =>
    have e : add y (add x P) = add x (add y P) := by
      funext z; simp [add, or_left_comm]
    have := ih P
    have := ih (add y P)
    simp only [total,e,List.length_cons,Nat.pow_succ]
    omega

theorem dr (M : Rank α) (x : α) (t : List α) {P Q : Mask α} (pq : Sub P Q) :
    total M (add x Q) t + total M P t ≤ total M (add x P) t + total M Q t := by
  induction t generalizing P Q with
  | nil => exact M.diminish x P Q pq
  | cons y t ih =>
    have e (A : Mask α) : add y (add x A) = add x (add y A) := by
      funext z; simp [add, or_left_comm]
    have := ih pq
    have := ih (show Sub (add y P) (add y Q) from fun _ h => Or.imp_right (pq _) h)
    simp only [total,e]
    omega

def forecast (M : Rank α) (x : α) (t : List α) (P : Mask α) : Prop :=
  2 * total M (add x P) t ≤ 2 * total M P t + 2^t.length

theorem nested (M : Rank α) (x : α) (t : List α) {P Q : Mask α} (pq : Sub P Q)
    (h : forecast M x t P) : forecast M x t Q := by
  have := dr M x t pq
  unfold forecast at *
  omega

def put (P A : Mask α) (x : α) := if A x then add x P else P

def finish (P A : Mask α) : List α → Mask α
  | [] => P
  | x::t => finish (put P A x) A t

def mistakes (M : Rank α) (P A : Mask α) : List α → Nat
  | [] => 0
  | x::t => (if (forecast M x t P ↔ A x) then 0 else 1) +
      mistakes M (put P A x) A t

/-- Twice the conditional probability of charging a mistake, scaled
by the number of future subsets. -/
def bill (M : Rank α) (P A : Mask α) : List α → Nat
  | [] => 0
  | x::t =>
    (if A x then total M (add x P) t - total M P t
     else total M P t + 2^t.length - total M (add x P) t) +
    2 * bill M (put P A x) A t

theorem identity (M : Rank α) (P A : Mask α) (xs : List α) :
    2 * (bill M P A xs + total M P xs) + 2^xs.length * sizeOfMask A xs =
      2^xs.length * (2 * M.r (finish P A xs) + xs.length) := by
  induction xs generalizing P with
  | nil => simp [bill,total,sizeOfMask,tally,finish]
  | cons x t ih =>
    specialize ih (put P A x)
    have := increment M x t P
    by_cases a : A x <;>
      simp [bill,total,finish,sizeOfMask,tally,put,a,Nat.pow_succ,Nat.mul_add,Nat.add_mul,
        Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] at ih ⊢ <;> rw [Nat.mul_left_comm t.length 2 (2^t.length)] <;> omega

theorem bound (M : Rank α) (P A : Mask α) (xs : List α) :
    2^xs.length * mistakes M P A xs ≤ 4 * bill M P A xs := by
  induction xs generalizing P with
  | nil => simp [mistakes,bill]
  | cons x t ih =>
    specialize ih (put P A x)
    have := increment M x t P
    by_cases a : A x <;> by_cases f : forecast M x t P <;>
      simp [mistakes,bill,put,a,f,Nat.pow_succ,Nat.mul_add,
        Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] at ih ⊢ <;>
      unfold forecast at f <;> omega

end
end LinearMatroid.PrefixForecast

namespace LinearMatroid.PrefixForecast
open Classical
noncomputable section
variable {α : Type}

theorem filled (P A : Mask α) (xs : List α) :
    finish P A xs = fun z => P z ∨ z ∈ xs ∧ A z := by
  induction xs generalizing P with
  | nil => funext z; simp [finish]
  | cons x t ih =>
    rw [finish,ih]
    funext z
    by_cases h : A x <;> simp [put,add,h] <;> grind

/-- Whole-ground mistake bound, without subtraction or a balance assumption.
In real units the RHS after rearrangement is 4(D + r(A) - |A|/2). -/
theorem whole (M : Rank α) (A : Mask α) (xs : List α) (full : ∀ x, x ∈ xs) :
    2^xs.length * mistakes M (fun _ => False) A xs +
    4 * total M (fun _ => False) xs + 2 * (2^xs.length * sizeOfMask A xs) ≤
    2 * (2^xs.length * (2*M.r A + xs.length)) := by
  have a := identity M (fun _ => False) A xs
  have b := bound M (fun _ => False) A xs
  have e : finish (fun _ => False) A xs = A := by
    rw [filled]; funext z; simp [full]
  rw [e] at a
  omega

/-- The sorted prefix masks at any stage. -/
def chain : List (Mask α) → Prop
  | [] => True
  | A::l => (∀ B ∈ l, Sub A B) ∧ chain l

def past (ys : List α) (A : Mask α) : Mask α := seen A ys
def says (M : Rank α) (x : α) (ys t : List α) (A : Mask α) :=
  forecast M x t (past ys A)

def slot (P : Mask α → Prop) (l : List (Mask α)) :=
  (l.filter (fun A => decide (¬ P A))).length

def wrong (P Q : Mask α → Prop) (l : List (Mask α)) :=
  (l.filter (fun A => decide (¬ (P A ↔ Q A)))).length

theorem distance (P Q : Mask α → Prop) (l : List (Mask α))
    (h : chain l) (p : ∀ A B, Sub A B → P A → P B)
    (q : ∀ A B, Sub A B → Q A → Q B) :
    (slot P l - slot Q l) + (slot Q l - slot P l) = wrong P Q l := by
  induction l with
  | nil => simp [slot,wrong]
  | cons A l ih =>
    have z (R : Mask α → Prop) (m : ∀ A B, Sub A B → R A → R B) (a : R A) :
        slot R l = 0 := by
      suffices (l.filter (fun B => decide (¬ R B))) = [] by simp only [slot,this,List.length_nil]
      rw [List.filter_eq_nil_iff]
      intro B hb
      simp [m A B (h.1 B hb) a]
    specialize ih h.2
    by_cases a : P A <;> by_cases b : Q A
    · simp [slot,wrong,a,b] at ih ⊢; omega
    · have := z P p a
      simp [slot,wrong,a,b] at ih ⊢
      simp only [slot,decide_not] at this
      omega
    · have := z Q q b
      simp [slot,wrong,a,b] at ih ⊢
      simp only [slot,decide_not] at this
      omega
    · simp [slot,wrong,a,b] at ih ⊢; omega

theorem slot_error (M : Rank α) (x : α) (ys t : List α)
    (l : List (Mask α)) (h : chain l) :
    let P := says M x ys t
    let Q : Mask α → Prop := fun A => A x
    (slot P l - slot Q l) + (slot Q l - slot P l) = wrong P Q l := by
  apply distance _ _ _ h
  · intro A B sub
    apply nested
    exact fun z hz => ⟨hz.1,sub z hz.2⟩
  · exact fun _ _ sub => sub x

end
end LinearMatroid.PrefixForecast
