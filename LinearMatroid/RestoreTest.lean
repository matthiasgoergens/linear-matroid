import LinearMatroid.PairBudget

/-! Restore a deleted set and count only its actual winners.
Lists scan from the tail, as in LocalOrder. -/
namespace LinearMatroid.RestoreTest
open Classical LocalOrder PairBudget
noncomputable section
variable {α : Type}

def outside (H : Mask α) : Mask α := fun x => ¬ H x

def hits (L : Mask α) (p : α → List α → Prop) :=
  tally (fun x t => L x ∧ p x t)

private theorem exchange (M : Rank α) (F L H : Mask α) (xs : List α)
    (inc : Sub H L) :
    hits L (pick M F (outside H)) xs + tally (pick M F allItems) xs ≤
    hits L (pick M F allItems) xs + tally (pick M F (outside H)) xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have old (a : pick M F allItems x t) (b : ¬ L x) : pick M F (outside H) x t :=
      ⟨fun hx => b (inc x hx),Rank.smaller (fun _ h =>
        h.imp_right (fun u => ⟨u.1,trivial⟩)) a.2⟩
    simp only [hits,tally] at *
    grind

theorem restore (M : Rank α) (F L H : Mask α) (xs : List α) (inc : Sub H L) :
    hits L (pick M F (outside H)) xs ≤ hits L (pick M F allItems) xs := by
  have a := exchange M F L H xs inc
  have b := total M F (outside H) xs
  have c := total M F allItems xs
  have d := total M (pool F (outside H) xs) allItems xs
  have eq : pool (pool F (outside H) xs) allItems xs = pool F allItems xs := by
    funext x
    simp only [pool,seen,allItems]
    grind
  rw [eq] at d
  omega

def cost (p q : α → List α → Prop) :=
  tally (fun x t => p x t ∧ ¬ q x t)

theorem compareHits (L : Mask α) (p q : α → List α → Prop) (xs : List α) :
    hits L p xs ≤ hits L q xs + cost p q xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    simp only [hits,cost,tally] at *
    grind

/-- F is the common restriction, A and B are the two fixings, q is
a prediction for B. Only winners restored inside L need be paid for. -/
theorem test (M : Rank α) (F A B L H : Mask α) (xs : List α)
    (q : α → List α → Prop) (inc : Sub H L) (fa : Sub F A) (fb : Sub F B) :
    hits L (pick M A (outside H)) xs ≤ hits L q xs +
      cost (pick M B allItems) q xs + diff M F B xs := by
  have a := restore M A L H xs inc
  have b := compareHits L (pick M A allItems) (pick M B allItems) xs
  have c := compareHits L (pick M B allItems) q xs
  have d := PairBudget.test M F A B fa fb xs xs (fun _ => Iff.rfl)
  unfold cost at *
  unfold diff at *
  omega

open SampleCut
variable {β : Type}

def selected : List (β × β) → Mask β → Nat
  | [], _ => 0
  | (u,v)::es, S => edge u v S + selected es S

theorem sumSelected (cs : List β) (es : List (β × β))
    (valid : ∀ e ∈ es, e.1 ∈ cs ∧ e.2 ∈ cs ∧ e.1 ≠ e.2) :
    4 * mass cs (selected es) = es.length * mass cs (fun _ => 1) := by
  induction es with
  | nil =>
    have z (ys : List β) : mass ys (fun _ => 0) = 0 := by
      induction ys <;> simp_all [mass]
    simp [show selected ([] : List (β × β)) = fun _ => 0 by rfl,z]
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    obtain ⟨a,b,c⟩ := valid (u,v) (by simp)
    have q := quarter cs u v a b c
    have eq := ih (fun e h => valid e (List.mem_cons_of_mem _ h))
    rw [show selected ((u,v)::es) = fun S => edge u v S + selected es S by rfl,
        linear,Nat.mul_add,List.length_cons,Nat.add_mul,Nat.one_mul,eq,← q,Nat.add_comm]

private theorem cap (cs : List β) (f : Mask β → Nat) (k : Nat) (h : ∀ S, f S ≤ k) :
    mass cs f ≤ k * mass cs (fun _ => 1) := by
  induction cs generalizing f with
  | nil => simpa [mass] using h (fun _ => False)
  | cons x xs ih =>
    rw [mass,mass,Nat.mul_add]
    exact Nat.add_le_add (ih f h) (ih _ (fun S => h (flip x S)))

theorem loss (cs : List β) (es : List (β × β)) (w c e z : Nat)
    (valid : ∀ a ∈ es, a.1 ∈ cs ∧ a.2 ∈ cs ∧ a.1 ≠ a.2)
    (tests : ∀ S, selected es S ≤ e + z + c + w)
    (defect : e ≤ w + c) :
    es.length ≤ 8 * (w+c) + 4*z := by
  have h := Nat.mul_le_mul_left 4 (cap cs _ _ tests)
  rw [sumSelected cs es valid,← Nat.mul_assoc] at h
  have pos (ys : List β) : 0 < mass ys (fun _ => 1) := by
    induction ys with
    | nil => exact Nat.zero_lt_one
    | cons x xs ih => rw [mass]; omega
  have := Nat.le_of_mul_le_mul_right h (pos cs)
  omega

end
end LinearMatroid.RestoreTest
