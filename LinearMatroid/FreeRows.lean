import LinearMatroid.Repair

/-! Counting residual improvements by toggling a single free row.
Mass is unnormalised with inclusion probability 1/(c+1). -/
namespace LinearMatroid.FreeRows
open Classical Repair
noncomputable section
variable {α : Type}

theorem toggle (c : Nat) (xs : List α) (nd : xs.Nodup) (b : α) (mem : b ∈ xs)
    (f : Mask α → Nat) :
    massD c xs (fun S => if S b then 0 else f (add b S)) =
    c * massD c xs (fun S => if S b then f S else 0) := by
  have idem (S : Mask α) : add b (add b S) = add b S := by
    funext y; simp [add]
  have h := coin c xs nd b mem (fun S => f (add b S)) (fun S => by rw [idem])
  have eq (S : Mask α) : (if S b then f (add b S) else 0) =
      (if S b then f S else 0) := by
    split
    next hb =>
      rw [show add b S = S by funext y; simp [add]; grind]
    next => rfl
  simp only [eq] at h
  have u := plus c xs (fun S => if S b then 0 else f (add b S))
    (fun S => if S b then f (add b S) else 0)
  have e (S : Mask α) : (if S b then 0 else f (add b S)) +
      (if S b then f (add b S) else 0) = f (add b S) := by split <;> simp
  simp only [e] at u
  simp only [eq] at u
  rw [Nat.add_mul,Nat.one_mul] at h
  omega

/-- For a fixed outsider, N S lists improving partners at the lifted optimum.
A free row leaves this optimum unchanged when released. -/
def residual (N : Mask α → Mask α) (S : Mask α) (b : α) :=
  N S b ∧ (∀ y, S y → ¬ N S y) ∧ N (add b S) = N S

def sole (N : Mask α → Mask α) (S : Mask α) (b : α) :=
  S b ∧ N S b ∧ ∀ y, S y → N S y → y = b

def bit (P : Prop) : Nat := if P then 1 else 0

theorem charge (c : Nat) (xs : List α) (nd : xs.Nodup) (b : α) (mem : b ∈ xs)
    (N : Mask α → Mask α) :
    massD c xs (fun S => bit (residual N S b)) ≤
    c * massD c xs (fun S => bit (sole N S b)) := by
  have h := toggle c xs nd b mem (fun S => bit (sole N S b))
  have eq (S : Mask α) : (if S b then bit (sole N S b) else 0) = bit (sole N S b) := by
    by_cases a : S b <;> simp [a,bit,sole]
  simp only [eq] at h
  rw [← h]
  apply mono
  intro S
  by_cases a : residual N S b
  · obtain ⟨u,v,w⟩ := a
    have z : sole N (add b S) b := by
      unfold sole
      rw [w]
      exact ⟨Or.inl rfl,u,fun y hy ny => hy.resolve_right (fun s => v y s ny)⟩
    simp [bit,z,show ¬ S b from fun s => v b s u] <;> split <;> decide
  · simp [bit,a]

def count (P : Mask α) (ys : List α) := (ys.map fun b => bit (P b)).sum

theorem column (c : Nat) (xs : List α) (nd : xs.Nodup) (N : Mask α → Mask α) :
    massD c xs (fun S => count (residual N S) xs) ≤
    c * massD c xs (fun S => bit (∃ b, S b ∧ N S b)) := by
  have total (ys : List α) (sub : ys ⊆ xs) :
      massD c xs (fun S => count (residual N S) ys) ≤
      c * massD c xs (fun S => count (sole N S) ys) := by
    induction ys with
    | nil =>
      have z := plus c xs (fun _ => 0) (fun _ => 0)
      simp only [Nat.add_zero] at z
      simp [count,show massD c xs (fun _ => 0) = 0 by omega]
    | cons b t ih =>
      have a := charge c xs nd b (sub (by simp)) N
      have h := ih (fun y hy => sub (by simp [hy]))
      simp only [count,List.map_cons,List.sum_cons,plus,Nat.mul_add] at *
      omega
  refine Nat.le_trans (total xs (fun _ h => h)) (Nat.mul_le_mul_left _ (mono _ _ _ _ ?_))
  intro S
  suffices ∀ ys : List α, ys.Nodup →
      count (sole N S) ys ≤ bit (∃ b, S b ∧ N S b) from this xs nd
  intro ys h
  induction ys with
  | nil => simp [count]
  | cons b t ih =>
    obtain ⟨a,d⟩ := List.nodup_cons.mp h
    by_cases u : sole N S b
    · have z : count (sole N S) t = 0 := by
        clear ih d h
        induction t with
        | nil => rfl
        | cons y t ih =>
          simp only [List.mem_cons,not_or] at a
          have no : ¬ sole N S y := fun s => a.1 (u.2.2 y s.1 s.2.1).symm
          simp [count] at ih ⊢
          simp [bit,no] at *
          exact ih a.2
      have yes : ∃ x, S x ∧ N S x := ⟨b,u.1,u.2.1⟩
      simp [count] at z ⊢
      rw [z]; simp [bit,u,yes]
    · simpa [count,bit,u] using ih d

end
end LinearMatroid.FreeRows
