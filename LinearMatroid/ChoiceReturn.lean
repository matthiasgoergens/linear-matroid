import LinearMatroid.ChoiceSpan

/-! Leave-one-out sampling, with one present and d absent tickets. -/
namespace LinearMatroid.ChoiceReturn
open Classical ChoiceSpan
noncomputable section
variable {α : Type}

def mass (d : Nat) : List α → (SetOf α → Nat) → Nat
  | [], f => f (fun _ => False)
  | x::xs, f => d * mass d xs f + mass d xs (fun S => f (ins x S))

theorem linear (d : Nat) (xs : List α) (f g : SetOf α → Nat) :
    mass d xs (fun S => f S + g S) = mass d xs f + mass d xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    simp only [mass]
    rw [ih,ih (fun S => f (ins x S)) (fun S => g (ins x S)),Nat.mul_add]
    omega

theorem bound (d : Nat) (xs : List α) (f : SetOf α → Nat) (k : Nat)
    (h : ∀ S, f S ≤ k) : mass d xs f ≤ (d+1)^xs.length * k := by
  induction xs generalizing f with
  | nil => simpa [mass] using h (fun _ => False)
  | cons x xs ih =>
    rw [mass,List.length_cons,Nat.pow_succ,Nat.mul_comm _ (d+1),Nat.mul_assoc,
      Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left d (ih f h)) (ih _ fun S => h _)

theorem absent (d : Nat) (xs : List α) (x : α) (fresh : x ∉ xs)
    (f g : SetOf α → Nat) (eq : ∀ S, ¬S x → f S = g S) :
    mass d xs f = mass d xs g := by
  induction xs generalizing f g with
  | nil => exact eq _ (fun h => h)
  | cons y ys ih =>
    simp at fresh
    rw [mass,mass,ih fresh.2 f g eq,ih fresh.2 _ _ (fun S a =>
      eq (ins y S) (fun h => h.elim fresh.1 a))]

theorem flip (d : Nat) (xs : List α) (nd : xs.Nodup) (x : α) (mem : x ∈ xs)
    (f g : SetOf α → Nat) (off : ∀ S, ¬S x → g S = 0)
    (on : ∀ S, f (ins x S) = 0) (pair : ∀ S, ¬S x → f S = g (ins x S)) :
    mass d xs f = d * mass d xs g := by
  induction xs generalizing f g with
  | nil => simp at mem
  | cons y ys ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [mass,mass]
    rcases List.mem_cons.mp mem with e|m
    · subst y
      have a := absent d ys x fresh f (fun S => g (ins x S)) pair
      have z := absent d ys x fresh g (fun S => f (ins x S))
        (fun S h => (off _ h).trans (on S).symm)
      have u := bound d ys (fun S => f (ins x S)) 0 (fun S => Nat.le_of_eq (on S))
      simp at u
      rw [a,z,u]
      simp
    · have ne : x ≠ y := fun e => fresh (e ▸ m)
      have comm (S : SetOf α) : ins y (ins x S) = ins x (ins y S) := by
        funext z; simp only [ins]; grind
      rw [ih tail m f g off on pair,ih tail m (fun S => f (ins y S)) (fun S => g (ins y S))
        (fun S h => off _ fun z => z.elim ne h)
        (fun S => by rw [comm,on])
        (fun S h => by rw [comm]; exact pair _ fun z => z.elim ne h),Nat.mul_add]

variable (cl : SetOf α → SetOf α)

def small (r : Nat) (S : SetOf α) :=
  ∃ l : List α, l.length ≤ r ∧ (∀ x ∈ l, S x) ∧ sub S (cl (fun y => y ∈ l))

def out (r : Nat) (x : α) (S : SetOf α) := small cl r S ∧ ¬cl S x

def incoming (r : Nat) (x : α) (S : SetOf α) :=
  S x ∧ out cl r x (fun y => S y ∧ y ≠ x)

def bill (xs : List α) (f : α → SetOf α → Prop) (S : SetOf α) :=
  (xs.filter fun x => decide (f x S)).length

theorem switch (ext : ∀ S, sub S (cl S)) (d r : Nat)
    (xs : List α) (nd : xs.Nodup) (ys : List α) (incl : ys ⊆ xs) :
    mass d xs (bill ys (out cl r)) = d * mass d xs (bill ys (incoming cl r)) := by
  induction ys with
  | nil =>
    have z := bound d xs (bill [] (out cl r)) 0 (fun S => by simp [bill])
    have w := bound d xs (bill [] (incoming cl r)) 0 (fun S => by simp [bill])
    simp at z w
    rw [z,w,Nat.mul_zero]
  | cons x ys ih =>
    let cost := fun (f : α → SetOf α → Prop) (S : SetOf α) => if f x S then 1 else 0
    have a := flip d xs nd x (incl (.head _)) (cost (out cl r)) (cost (incoming cl r))
      (fun S h => by simp [cost,incoming,h])
      (fun S => by simp [cost,out,ext _ x (show ins x S x from .inl rfl)])
      (fun S h => by
        have e : (fun y => ins x S y ∧ y ≠ x) = S := by
          funext y; simp only [ins]; grind
        simp only [cost,incoming,e,show ins x S x from .inl rfl,true_and])
    have cons (f : α → SetOf α → Prop) :
        bill (x::ys) f = fun S => cost f S + bill ys f S := by
      funext S; by_cases h : f x S <;> simp [bill,cost,h,Nat.add_comm]
    rw [cons,cons,linear,linear,a,ih (fun _ m => incl (.tail _ m)),Nat.mul_add]

/-- If any deletion leaves a small generator, that generator plus
the deleted key contains every essential element of the sample. -/
theorem reverseBound (inc : ∀ S T, sub S T → sub (cl S) (cl T))
    (r : Nat) (xs : List α) (nd : xs.Nodup) (S : SetOf α) :
    bill xs (incoming cl r) S ≤ r+1 := by
  by_cases h : ∃ x, incoming cl r x S
  · obtain ⟨x,_,⟨l,len,valid,gen⟩,_⟩ := h
    refine Nat.le_trans (List.Nodup.length_le_of_subset (nd.filter _) (l₂ := x::l) ?_)
      (by simp; omega)
    intro y m
    have z : incoming cl r y S := of_decide_eq_true (List.mem_filter.mp m).2
    by_cases e : y = x
    · simp [e]
    by_cases a : y ∈ l
    · simp [a]
    exact False.elim (z.2.2 (inc (fun w => w ∈ l) _ (fun w b =>
      ⟨(valid w b).1,fun eq => a (eq ▸ b)⟩) y (gen y ⟨z.1,e⟩)))
  have h : ∀ x, ¬incoming cl r x S := fun x a => h ⟨x,a⟩
  unfold bill
  rw [List.filter_eq_nil_iff.mpr (by simp [h])]
  simp

theorem sampling (ext : ∀ S, sub S (cl S))
    (inc : ∀ S T, sub S T → sub (cl S) (cl T)) (d r : Nat)
    (xs : List α) (nd : xs.Nodup) :
    mass d xs (bill xs (out cl r)) ≤ d * ((d+1)^xs.length * (r+1)) := by
  rw [switch cl ext d r xs nd xs (fun _ m => m)]
  exact Nat.mul_le_mul_left _ (bound _ _ _ _ (reverseBound cl inc r xs nd))
/-- Starting at the minimum cost m, expand a threshold through all
options within factor A. The input list omits one minimiser. -/
theorem gap (A : Nat) (pos : 1 ≤ A) (l : List Nat) (m : Nat) :
    ∃ t, m ≤ t ∧ t ≤ A^l.length*m ∧ ∀ y ∈ l, y ≤ t ∨ A*t < y := by
  by_cases h : ∃ x ∈ l, m < x ∧ x ≤ A*m
  · obtain ⟨x,hx,lo,hi⟩ := h
    obtain ⟨t,a,b,c⟩ := gap A pos (l.erase x) x
    refine ⟨t,by omega,?_,?_⟩
    · apply Nat.le_trans b
      apply Nat.le_trans (Nat.mul_le_mul_left _ hi)
      rw [← Nat.mul_assoc,← Nat.pow_succ,List.length_erase_of_mem hx,
        show (l.length - 1).succ = l.length by have := List.length_pos_of_mem hx; omega]
      exact Nat.le_refl _
    intro y hy
    by_cases e : y = x
    · exact .inl (by omega)
    exact c y ((List.mem_erase_of_ne e).mpr hy)
  refine ⟨m,Nat.le_refl _,Nat.le_mul_of_pos_left _ (Nat.pow_pos pos),?_⟩
  intro y hy
  by_cases b : y ≤ m
  · exact .inl b
  exact .inr (Nat.lt_of_not_ge fun g => h ⟨y,hy,by omega,g⟩)
termination_by l.length
decreasing_by rw [List.length_erase_of_mem hx]; have := List.length_pos_of_mem hx; omega

end
end LinearMatroid.ChoiceReturn
