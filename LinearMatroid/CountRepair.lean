import LinearMatroid.JointRepair
import LinearMatroid.LabelSquare

namespace LinearMatroid.CountRepair
open Classical
noncomputable section
variable {α β : Type}

structure Poly (α : Type) where
  f : Mask α → Nat
  zero : f (fun _ => False) = 0
  mono : ∀ A B, Sub A B → f A ≤ f B
  sub : ∀ A B, f (fun i => A i ∧ B i) + f (fun i => A i ∨ B i) ≤ f A + f B

def outside (p : β → α) (Y : Mask β) (A : Mask α) (y : β) :=
  Y y ∧ ¬ A (p y)

def fee (f : Poly α) (p : β → α) (ys : List β) (Y : Mask β) (A : Mask α) :=
  f.f A + sizeOfMask (outside p Y A) ys

theorem cross (p : β → α) (ys : List β) (Y Z : Mask β) (A B : Mask α) :
    sizeOfMask (outside p (fun y => Y y ∧ Z y) (fun i => A i ∧ B i)) ys +
    sizeOfMask (outside p (fun y => Y y ∨ Z y) (fun i => A i ∨ B i)) ys ≤
    sizeOfMask (outside p Y A) ys + sizeOfMask (outside p Z B) ys := by
  unfold sizeOfMask outside
  induction ys with
  | nil => simp [tally]
  | cons y ys ih =>
    by_cases h : Y y <;> by_cases g : Z y <;>
      by_cases a : A (p y) <;> by_cases b : B (p y) <;>
      simp [tally,h,g,a,b] at ih ⊢ <;> omega

private theorem minimum (g : Mask α → Nat) : ∃ a, ∀ b, g a ≤ g b := by
  suffices ∀ n, ∀ c, g c = n → ∃ a, ∀ b, g a ≤ g b from this _ (fun _ => False) rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c h
    by_cases r : ∃ b, g b < n
    · obtain ⟨b,hb⟩ := r
      exact ih _ hb b rfl
    · exact ⟨c,fun b => Nat.le_of_not_lt (fun e => r ⟨b,by omega⟩)⟩

def opt (f : Poly α) (p : β → α) (ys : List β) (Y : Mask β) :=
  Classical.choose (minimum (fee f p ys Y))

def liftRank (f : Poly α) (p : β → α) (ys : List β) (Y : Mask β) :=
  fee f p ys Y (opt f p ys Y)

theorem upper (f : Poly α) (p : β → α) (ys : List β) (Y : Mask β) (A : Mask α) :
    liftRank f p ys Y ≤ fee f p ys Y A :=
  Classical.choose_spec (minimum (fee f p ys Y)) A

theorem submod (f : Poly α) (p : β → α) (ys : List β) (Y Z : Mask β) :
    liftRank f p ys (fun y => Y y ∧ Z y) + liftRank f p ys (fun y => Y y ∨ Z y) ≤
    liftRank f p ys Y + liftRank f p ys Z := by
  let A := opt f p ys Y
  let B := opt f p ys Z
  have lo := upper f p ys (fun y => Y y ∧ Z y) (fun i => A i ∧ B i)
  have hi := upper f p ys (fun y => Y y ∨ Z y) (fun i => A i ∨ B i)
  have h := f.sub A B
  have g := cross p ys Y Z A B
  change _ ≤ fee f p ys Y A + fee f p ys Z B
  unfold fee at lo hi ⊢
  omega

private theorem countMono (Y Z : Mask β) (sub : Sub Y Z) (ys : List β) :
    sizeOfMask Y ys ≤ sizeOfMask Z ys := by
  unfold sizeOfMask
  induction ys with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    have := sub y
    simp only [tally]
    split <;> split <;> first | omega | grind

theorem mono (f : Poly α) (p : β → α) (ys : List β) (Y Z : Mask β) (sub : Sub Y Z) :
    liftRank f p ys Y ≤ liftRank f p ys Z := by
  apply Nat.le_trans (upper f p ys Y (opt f p ys Z))
  exact Nat.add_le_add_left (countMono _ _ (fun y h => ⟨sub y h.1,h.2⟩) ys) _

private theorem countZero (Y : Mask β) (no : ∀ y, ¬Y y) (ys : List β) :
    sizeOfMask Y ys = 0 := by
  unfold sizeOfMask
  induction ys with
  | nil => rfl
  | cons y ys ih => simp only [tally,ite_eq_right (no y), ih]

private theorem single (y : β) (ys : List β) (nd : ys.Nodup) :
    sizeOfMask (fun i => i = y) ys ≤ 1 := by
  suffices sizeOfMask (fun i => i = y) ys = if y ∈ ys then 1 else 0 by
    rw [this]; split <;> omega
  unfold sizeOfMask
  induction ys with
  | nil => simp [tally]
  | cons i ys ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    by_cases e : i = y
    · subst i; simp [tally, ih b, a]
    · simp [tally, e, Ne.symm e, ih b]

/-- The lifted function satisfies the matroid rank interface on
distinct copies. -/
def clones (f : Poly α) (p : β → α) (ys : List β) (nd : ys.Nodup) : Rank β where
  r := liftRank f p ys
  zero := by
    have h := upper f p ys (fun _ => False) (fun _ => False)
    unfold fee at h
    rw [f.zero,countZero _ (by simp [outside])] at h
    exact Nat.eq_zero_of_le_zero h
  step y A := by
    refine ⟨mono f p ys A _ (fun _ h => Or.inr h),?_⟩
    have u := upper f p ys (fun i => i = y) (fun _ => False)
    unfold fee at u
    rw [f.zero] at u
    have c := countMono (outside p (fun i => i = y) (fun _ => False))
      _ (fun i h => h.1) ys
    have d := single y ys nd
    have h := submod f p ys (fun i => i = y) A
    unfold add
    omega
  diminish y A B sub := by
    have h := submod f p ys (add y A) B
    have a := mono f p ys A (fun i => add y A i ∧ B i)
      (fun i t => ⟨Or.inr t,sub i t⟩)
    have eq : (fun i => add y A i ∨ B i) = add y B := by
      funext i
      have := sub i
      unfold add
      apply propext
      grind
    rw [eq] at h
    omega

/-- The capacity hypothesis follows by adding missing groups one
at a time if each has at least its singleton value many copies. -/
theorem groups (f : Poly α) (p : β → α) (ys : List β) (X : Mask α)
    (capacity : ∀ A, f.f X ≤ f.f A + sizeOfMask (outside p (fun y => X (p y)) A) ys) :
    liftRank f p ys (fun y => X (p y)) = f.f X := by
  apply Nat.le_antisymm _ (capacity _)
  have h := upper f p ys (fun y => X (p y)) X
  unfold fee at h
  rw [countZero _ (by simp [outside])] at h
  exact h

private theorem peel (p : β → α) (ys : List β) (X A : Mask α) (i : α)
    (inc : X i) (new : ¬ A i) :
    sizeOfMask (outside p (fun y => X (p y)) A) ys =
      sizeOfMask (outside p (fun y => X (p y)) (add i A)) ys +
      sizeOfMask (fun y => p y = i) ys := by
  unfold sizeOfMask
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [tally]
    by_cases e : p y = i
    · simp only [outside,add,e,inc,new] at ih ⊢
      simp at ih ⊢
      omega
    · simp [outside,add,e] at ih ⊢
      rw [ih, Nat.add_assoc _ _ (tally (fun x _ => p x = i) ys)]
      by_cases hx : X (p y) <;> by_cases ha : A (p y) <;> simp [hx,ha]

theorem capacity (f : Poly α) (p : β → α) (ys : List β) (X A : Mask α)
    (keys : List α) (complete : ∀ i, X i → A i ∨ i ∈ keys)
    (room : ∀ i, f.f (fun j => j = i) ≤ sizeOfMask (fun y => p y = i) ys) :
    f.f X ≤ f.f A + sizeOfMask (outside p (fun y => X (p y)) A) ys := by
  induction keys generalizing A with
  | nil =>
    apply Nat.le_trans (f.mono X A (fun i h => by simpa using complete i h))
    omega
  | cons i keys ih =>
    by_cases h : X i ∧ ¬ A i
    · have sub := f.sub (fun j => j = i) A
      have step := ih (add i A) (by
        intro j hj
        have c := complete j hj
        simp only [List.mem_cons] at c
        unfold add
        grind)
      unfold add at step
      rw [peel p ys X A i h.1 h.2]
      have := room i
      unfold add
      omega
    · apply ih A
      intro j hj
      have c := complete j hj
      simp only [List.mem_cons] at c
      grind

theorem fullGroups (f : Poly α) (p : β → α) (ys : List β)
    (keys : List α) (full : ∀ i, i ∈ keys)
    (room : ∀ i, f.f (fun j => j = i) ≤ sizeOfMask (fun y => p y = i) ys) (X : Mask α) :
    liftRank f p ys (fun y => X (p y)) = f.f X :=
  groups f p ys X (fun A => capacity f p ys X A keys (fun i _ => Or.inr (full i)) room)

end
end LinearMatroid.CountRepair
