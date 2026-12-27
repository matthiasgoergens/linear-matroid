import LinearMatroid.CountCover

/-! A path-dependent code for greedy vectors. -/
namespace LinearMatroid.DropCode
open Classical CountRepair CountCover SwapComponents
noncomputable section
variable {α : Type} {f : Poly α} {p : α → α → Prop} {v w : α → Nat}
  {S : Mask α} {n : Nat} {x : α}

def Ready (f : Poly α) (p : α → α → Prop) (v : α → Nat) (S : Mask α) (x : α) :=
  avail p S x ∧ inc f x S = v x

inductive Run (f : Poly α) (p : α → α → Prop) (v : α → Nat) : Mask α → Nat → Prop
  | done {S : Mask α} : (∀ x, S x) → Run f p v S 0
  | step {S : Mask α} {n : Nat} {x : α} : Ready f p v S x → Run f p v (add x S) n → Run f p v S (n+1)

theorem later (a : avail p S x) {y : α} (ne : x ≠ y) : avail p (add y S) x :=
  ⟨fun h => h.elim ne a.1, fun i hi => Or.inr (a.2 i hi)⟩

theorem bound (r : Run f p v S n) (a : avail p S x) : v x ≤ inc f x S := by
  induction r with
  | done h => exact (a.1 (h x)).elim
  | @step S n y h _ ih =>
    by_cases e : x = y
    · subst y; exact Nat.le_of_eq h.2.symm
    have b := later a e
    exact Nat.le_trans (ih b) (dr f x (show Sub S (add y S) from fun _ hi => Or.inr hi) b.1)

/-- Slide any ready key to the front, without changing the vector. -/
theorem promote (r : Run f p v S (n+1)) (a : Ready f p v S x) :
    Run f p v (add x S) n := by
  induction n generalizing S with
  | _ =>
    cases r with
    | @step _ _ y b t =>
      by_cases e : x = y
      · subst y; exact t
      have c := later a.1 e
      have d := dr f x (show Sub S (add y S) from fun _ h => Or.inr h) c.1
      have eq := Nat.le_antisymm d (a.2 ▸ bound t c : inc f x S ≤ inc f x (add y S))
      have keep := slide f x y (show Sub S S from fun _ h => h)
        (show Sub (add y S) (add y S) from fun _ h => h) c.1 eq.symm
      first
      | cases t with | done h => exact (c.1 (h x)).elim
      | rename_i n ih
        have u := ih t ⟨c,eq.trans a.2⟩
        rw [show add x (add y S) = add y (add x S) by funext z; simp [add,or_left_comm]] at u
        exact .step ⟨later b.1 (Ne.symm e), keep.trans b.2⟩ u

def bump (f : Poly α) (p : α → α → Prop) (S : Mask α) (y : α)
    (c : α → Nat) (x : α) :=
  if x = y then 0 else c x +
    if avail p S x ∧ inc f x (add y S) < inc f x S then 1 else 0

inductive Code (f : Poly α) (p : α → α → Prop) (id : α → Nat) (v : α → Nat) :
    Mask α → Nat → (α → Nat) → Prop
  | done {S : Mask α} : (∀ x, S x) → Code f p id v S 0 (fun _ => 0)
  | step {S : Mask α} {n : Nat} {y : α} {c : α → Nat} : Ready f p v S y →
      (∀ x, Ready f p v S x → id y ≤ id x) →
      Code f p id v (add y S) n c → Code f p id v S (n+1) (bump f p S y c)

theorem least {q : α → Prop} (id : α → Nat) (x : α) (hx : q x) :
    ∃ y, q y ∧ ∀ z, q z → id y ≤ id z := by
  suffices ∀ k, ∀ y, q y → id y ≤ k → ∃ y, q y ∧ ∀ z, q z → id y ≤ id z from
    this _ x hx (Nat.le_refl _)
  intro k
  induction k with
  | zero => exact fun y hy h => ⟨y,hy,fun z _ => by omega⟩
  | succ k ih =>
    intro y hy h
    by_cases a : ∃ z, q z ∧ id z ≤ k
    · obtain ⟨z,hz,b⟩ := a; exact ih z hz b
    exact ⟨y,hy,fun z hz => by have : ¬ id z ≤ k := fun b => a ⟨z,hz,b⟩; omega⟩

variable {id : α → Nat} {c : α → Nat}

theorem encode (id : α → Nat) (r : Run f p v S n) : ∃ c, Code f p id v S n c := by
  induction n generalizing S with
  | zero => cases r with | done h => exact ⟨_,.done h⟩
  | succ n ih =>
    have ex : ∃ y, Ready f p v S y := by cases r with | step h _ => exact ⟨_,h⟩
    obtain ⟨y,h⟩ := ex
    obtain ⟨z,a,b⟩ := least id y h
    obtain ⟨_,d⟩ := ih (promote r a)
    exact ⟨_,.step a b d⟩

theorem run (h : Code f p id v S n c) : Run f p v S n := by
  induction h with
  | done a => exact .done a
  | step a _ _ ih => exact .step a ih

theorem zero (h : Code f p id v S n c) (a : avail p S x) :
    c x = 0 ↔ inc f x S = v x := by
  induction h with
  | done b => exact (a.1 (b x)).elim
  | @step S n y c b _ t ih =>
    by_cases e : x = y
    · subst y; simp [bump,b.2]
    have u := later a e
    have low := bound (run t) u
    have high := dr f x (show Sub S (add y S) from fun _ h => Or.inr h) u.1
    have := ih u
    simp only [bump,ite_eq_right e, a, true_and]
    split <;> omega

/-- Omit the counters on a chain. Give all other keys priority. -/
theorem decode {d : α → Nat} (skip : Mask α)
    (inj : ∀ i j, id i = id j → i = j)
    (late : ∀ i j, skip i → ¬ skip j → id j < id i)
    (chain : ∀ i j, skip i → skip j → i ≠ j → p i j ∨ p j i)
    (a : Code f p id v S n c) (b : Code f p id w S n d)
    (eq : ∀ i, ¬ skip i → ¬ S i → c i = d i) :
    ∀ i, ¬ S i → v i = w i := by
  induction a generalizing d with
  | done h => exact fun i hi => (hi (h i)).elim
  | @step S n y c hy my t ih =>
    cases b with
    | @step _ _ z d hz mz u =>
      have same : y = z := by
        by_cases sy : skip y
        · by_cases sz : skip z
          · apply Classical.byContradiction
            intro ne
            exact (chain y z sy sz ne).elim
              (fun e => hy.1.1 (hz.1.2 y e)) (fun e => hz.1.1 (hy.1.2 z e))
          have r := (zero (Code.step hy my t) hz.1).mp
            ((eq z sz hz.1.1).trans (by simp [bump]))
          exact (Nat.not_le_of_gt (late y z sy sz) (my z ⟨hz.1,r⟩)).elim
        have s := (zero (Code.step hz mz u) hy.1).mp
          ((eq y sy hy.1.1).symm.trans (by simp [bump]))
        have l := mz y ⟨hy.1,s⟩
        by_cases sz : skip z
        · exact (Nat.not_le_of_gt (late z y sz sy) l).elim
        have r := (zero (Code.step hy my t) hz.1).mp
          ((eq z sz hz.1.1).trans (by simp [bump]))
        exact inj y z (Nat.le_antisymm (my z ⟨hz.1,r⟩) l)
      subst z
      intro i off
      by_cases e : i = y
      · subst i; exact hy.2.symm.trans hz.2
      refine ih u ?_ i (fun h => h.elim e off)
      intro j sj oj
      have ne : j ≠ y := fun h => oj (Or.inl h)
      have h := eq j sj (fun h => oj (Or.inr h))
      simpa [bump,ne] using h

end
end LinearMatroid.DropCode
