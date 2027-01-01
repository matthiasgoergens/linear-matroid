import LinearMatroid.PairedDelay

/-! After the pilot, change the preparation. Condition on the union
of pilot and fresh keys. Each possible choice now has a fixed live
subset, tested against a fair split of that union. -/
namespace LinearMatroid.AdaptiveDelay
open LocalOrder PairedDelay
variable {α β : Type}

theorem shrink (N : Node α β) (M : Rank β) {S T : Mask α}
    (sub : ∀ i, S i → T i) (i : α) (a : live N M T i) : live N M S i := by
  obtain ⟨x,h,b,c⟩ := a
  refine ⟨x,h,Rank.smaller ?_ b,fun v => c (Rank.smaller ?_ v)⟩
  · rintro z (⟨ne,p|⟨j,s,l,r⟩⟩|d)
    · exact .inl ⟨ne,.inl p⟩
    · exact .inl ⟨ne,.inr ⟨j,sub j s,l,r⟩⟩
    · exact .inr d
  · rintro z (⟨ne,p⟩|d)
    · refine .inl ⟨ne,?_⟩
      rintro (r|⟨j,s,l,r⟩)
      · exact p (.inl r)
      · exact p (.inr ⟨j,sub j s,l,r⟩)
    · exact .inr d

-- A pilot hit costs three fresh hits. Two bits pay for four more.
theorem chips (u z h : Nat) :
    2^(u+z+h) * (u - 3*z - 2*h - 2) ≤ 3^u := by
  by_cases small : u ≤ 3*z + 2*h + 2
  · have : u - 3*z - 2*h - 2 = 0 := by omega
    simp [this]
  have aux (k : Nat) : 2^(k+2)*k ≤ 3^(k+2) := by
    induction k with
    | zero => decide
    | succ k ih =>
      by_cases a : k < 2
      · have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl|rfl <;> decide
      rw [show k+1+2 = k+2+1 by omega, Nat.pow_succ, Nat.pow_succ,
        Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (show 2*(k+1) ≤ k*3 by omega))
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ ih)
  let k := u - 3*z - 2*h - 2
  change 2^(u+z+h)*k ≤ _
  rw [show u+z+h = 4*z + 3*h + (k+2) by unfold k; omega,
      show u = 3*z + 2*h + (k+2) by unfold k; omega]
  obtain auxk := aux k
  simp only [Nat.pow_add, Nat.pow_mul, Nat.mul_assoc] at auxk ⊢
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
    (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (auxk))

/-- Sum over the fair split of the union. True marks a pilot key. -/
def total : List α → (List α → Nat) → Nat
  | [], f => f []
  | x::xs, f => total xs f + total xs (fun s => f (x::s))

def hits (a : α → Bool) (xs : List α) := (xs.filter a).length

theorem pot (a : α → Bool) (xs : List α) :
    total xs (fun s => 3^(hits a xs - hits a s)) = 2^(xs.length + hits a xs) := by
  have scale (f : List α → Nat) (ys : List α) :
      total ys (fun s => 3*f s) = 3*total ys f := by
    induction ys generalizing f with
    | nil => rfl
    | cons y ys ih => simp only [total, ih, Nat.mul_add]
  have congr (f g : List α → Nat) (ys : List α)
      (eq : ∀ s, s.Sublist ys → f s = g s) : total ys f = total ys g := by
    induction ys generalizing f g with
    | nil => exact eq [] .slnil
    | cons y ys ih =>
      rw [total,total,ih f g (fun s p => eq s (.cons y p)),
        ih (fun s => f (y::s)) (fun s => g (y::s)) (fun s p => eq _ (.cons_cons y p))]
  induction xs with
  | nil => simp [total,hits]
  | cons x xs ih =>
    cases a' : a x with
    | false =>
      simp only [total, hits, List.filter_cons, a', Bool.false_eq_true, ↓reduceIte,
        List.length_cons] at *
      rw [ih,show xs.length + 1 + (xs.filter a).length =
          xs.length + (xs.filter a).length + 1 by omega,Nat.pow_succ]; omega
    | true =>
      have step : total xs (fun s => 3^(hits a xs + 1 - hits a s)) =
          3 * total xs (fun s => 3^(hits a xs - hits a s)) := by
        rw [← scale]
        apply congr
        intro s p
        have l : hits a s ≤ hits a xs := (p.filter a).length_le
        rw [show hits a xs + 1 - hits a s = hits a xs - hits a s + 1 by omega,
          Nat.pow_succ,Nat.mul_comm]
      simp only [total,hits,List.filter_cons,a',↓reduceIte,List.length_cons,
        Nat.succ_sub_succ_eq_sub] at *
      rw [step,ih,show xs.length + 1 + ((xs.filter a).length + 1) =
          xs.length + (xs.filter a).length + 1 + 1 by omega,Nat.pow_succ,Nat.pow_succ]
      omega

theorem linear (xs : List α) (f g : List α → Nat) :
    total xs (fun s => f s + g s) = total xs f + total xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    rw [total,total,total,ih f g,ih (fun s => f (x::s)) (fun s => g (x::s))]
    omega

theorem scale (xs : List α) (c : Nat) (f : List α → Nat) :
    total xs (fun s => c*f s) = c*total xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp only [total, ih, Nat.mul_add]

theorem mono (xs : List α) (f g : List α → Nat)
    (le : ∀ s, s.Sublist xs → f s ≤ g s) : total xs f ≤ total xs g := by
  induction xs generalizing f g with
  | nil => exact le [] .slnil
  | cons x xs ih =>
    exact Nat.add_le_add (ih f g (fun s p => le s (.cons x p)))
      (ih (fun s => f (x::s)) (fun s => g (x::s)) (fun s p => le _ (.cons_cons x p)))

def excess (xs : List α) (h : Nat) (a : α → Bool) (s : List α) :=
  hits a xs - 4*hits a s - 2*h - 2

theorem single (xs : List α) (h : Nat) (a : α → Bool) :
    2^h * total xs (excess xs h a) ≤ 2^xs.length := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^hits a xs by exact Nat.pow_pos (by decide))
  rw [← Nat.mul_assoc,← Nat.pow_add,← scale, Nat.mul_comm _ (2^xs.length),
      ← Nat.pow_add,← pot]
  apply mono
  intro s p
  have l : hits a s ≤ hits a xs := (p.filter a).length_le
  have v := chips (hits a xs - hits a s) (hits a s) h
  rw [Nat.sub_add_cancel l,show hits a xs - hits a s - 3*hits a s - 2*h - 2 =
    excess xs h a s by unfold excess; omega] at v
  exact v

/-- Even selecting the live mask after seeing every pilot coin costs
only two extra hits per bit in the bound on the union. -/
theorem adaptive (xs : List α) (h : Nat) (menu : List (α → Bool))
    (size : menu.length ≤ 2^h) (pick : List α → α → Bool)
    (valid : ∀ s, s.Sublist xs → pick s ∈ menu) :
    total xs (fun s => excess xs h (pick s) s) ≤ 2^xs.length := by
  let sumCost := fun (ms : List (α → Bool)) (s : List α) =>
    (ms.map (fun a => excess xs h a s)).sum
  have bound (ms : List (α → Bool)) :
      2^h * total xs (sumCost ms) ≤ ms.length * 2^xs.length := by
    induction ms with
    | nil =>
      have zero (ys : List α) : total ys (fun _ => 0) = 0 := by
        induction ys <;> simp_all only [total, Nat.zero_add]
      simp [sumCost,zero]
    | cons a ms ih =>
      change 2^h * total xs (fun s => excess xs h a s + sumCost ms s) ≤ _
      rw [linear, Nat.mul_add, List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (single xs h a)
  apply Nat.le_trans (mono xs _ (sumCost menu) ?_)
  · exact Nat.le_of_mul_le_mul_left
      (Nat.le_trans (bound menu) (Nat.mul_le_mul_right _ size)) (Nat.pow_pos (by decide))
  · intro s p
    have one (ms : List (α → Bool)) (mem : pick s ∈ ms) :
        excess xs h (pick s) s ≤ sumCost ms s := by
      induction ms with
      | nil => simp at mem
      | cons a ms ih =>
        change _ ≤ excess xs h a s + sumCost ms s
        rcases List.mem_cons.mp mem with eq|tail
        · rw [eq]; omega
        · exact Nat.le_trans (ih tail) (Nat.le_add_left _ _)
    exact one menu (valid s p)

end LinearMatroid.AdaptiveDelay
