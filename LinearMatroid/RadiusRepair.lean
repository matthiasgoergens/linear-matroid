import LinearMatroid.InversionMatch

/-! Absolute prediction errors on a fixed ambient ground set. -/
namespace LinearMatroid.RadiusRepair
open InversionMatch
variable {α : Type}

theorem monotone (M : Rank α) (C A : Mask α) (sub : Sub C A)
    (xs : List α) (cover : ∀ x, A x → x ∈ xs) : M.r C ≤ M.r A := by
  have step (ys : List α) : M.r C ≤ M.r (fun x => C x ∨ (x ∈ ys ∧ A x)) := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      by_cases h : A y
      · have e : (fun x => C x ∨ (x ∈ y :: ys ∧ A x)) =
            add y (fun x => C x ∨ (x ∈ ys ∧ A x)) := by
          funext x
          by_cases eq : x = y <;> simp [add, eq, h]
        rw [e]
        exact Nat.le_trans ih (M.step ..).1
      · have e : (fun x => C x ∨ (x ∈ y :: ys ∧ A x)) =
            (fun x => C x ∨ (x ∈ ys ∧ A x)) := by
          funext x
          by_cases eq : x = y <;> simp [eq, h]
        rw [e]
        exact ih
  have e : (fun x => C x ∨ (x ∈ xs ∧ A x)) = A := by
    funext x
    exact propext ⟨fun a => a.elim (sub x) And.right, fun a => Or.inr ⟨cover x a,a⟩⟩
  exact e ▸ step xs

/-- Prefixing the contracted set and suffixing the deleted set gives
exactly the marginal test on a live label, even for dependent C. -/
theorem liftWin (M : Rank α) (p : Order α) (C U : Mask α) (x : α)
    (key : α → Nat) (xs : List α) (all : ∀ x, x ∈ xs)
    (pref : ∀ y, p.pos y < p.pos x ↔ C y ∨ (U y ∧ key y < key x)) :
    win M p x ↔
      let A := fun y => C y ∨ (U y ∧ key y < key x)
      M.r A - M.r C < M.r (add x A) - M.r C := by
  let A := fun y => C y ∨ (U y ∧ key y < key x)
  have eq : (fun y => p.pos y < p.pos x) = A := funext fun y => propext (pref y)
  unfold win
  rw [eq]
  change M.r A < M.r (add x A) ↔ M.r A - M.r C < M.r (add x A) - M.r C
  have h := monotone M C A (fun _ h => Or.inl h) xs (fun x _ => all x)
  omega

theorem liftAgree (D : α → α → Prop) (U : Mask α) (p q : Order α)
    (live : ∀ x y, D x y → U x → U y → (p.pos x < p.pos y ↔ q.pos x < q.pos y))
    (fixed : ∀ x y, ¬ (U x ∧ U y) → (p.pos x < p.pos y ↔ q.pos x < q.pos y)) :
    ∀ x y, D x y → (p.pos x < p.pos y ↔ q.pos x < q.pos y) := by
  intro x y h
  by_cases a : U x ∧ U y
  · exact live x y h a.1 a.2
  · exact fixed x y a

theorem routes (p q : Order α) (cost : α → α → Nat)
    (pairs : List (α × α)) (t : Nat)
    (agree : ∀ x y, cost x y ≤ t → (p.pos x < p.pos y ↔ q.pos x < q.pos y))
    (inv : ∀ z ∈ pairs, p.pos z.1 < p.pos z.2 ∧ q.pos z.2 < q.pos z.1) :
    pairs.length * (t+1) ≤ (pairs.map fun z => cost z.1 z.2).sum := by
  induction pairs with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨a,b⟩ := inv z (by simp)
    have h : t < cost z.1 z.2 := Nat.lt_of_not_ge fun le =>
      Nat.lt_asymm b ((agree _ _ le).mp a)
    have recu := ih fun x hx => inv x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons]
    omega

theorem rates (d : Nat) :
    (2*d+3) + d^2 = (d+1)^2 + 2 ∧
    (d+3)^2 = (1+2*d+(2*d+3)) + (d+1)^2 + 4 ∧
    (d+3)^2 + d + 12 = d^2 + 7*(d+3) := by
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one,
    Nat.one_mul, Nat.mul_comm 3 d]
  omega

end LinearMatroid.RadiusRepair
