import Std

/-! A nonadaptive probe can inspect at most one (shift, pair) address.
The decoder can use the shift for free. Sum the two-label Hamming
loss over all addresses and all tapes of independent fair orientations. -/
namespace LinearMatroid.ShiftPairs
variable {A W : Type} [DecidableEq A]

def loss (b : Bool) (guess : Bool × Bool) : Nat :=
  (if guess.1 = b then 0 else 1) + (if guess.2 = !b then 0 else 1)

theorem flipLoss (b : Bool) (g : Bool × Bool) :
    loss b g + loss (!b) g = 2 := by
  rcases g with ⟨x,y⟩
  cases b <;> cases x <;> cases y <;> decide

def total (ws : List W) (bit : W → Bool) (guess : W → Bool × Bool) :=
  (ws.map fun w => loss (bit w) (guess w)).sum

private theorem perm_sum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ a b => exact a.trans b

theorem unseen (ws : List W) (bit : W → Bool) (guess : W → Bool × Bool)
    (flip : W → W) (perm : (ws.map flip).Perm ws)
    (change : ∀ w, bit (flip w) = !bit w)
    (same : ∀ w, guess (flip w) = guess w) :
    total ws bit guess = ws.length := by
  have h : total ws bit guess + total (ws.map flip) bit guess = 2 * ws.length := by
    clear perm
    induction ws with
    | nil => simp [total]
    | cons w ws ih =>
      simp only [total, List.map_cons, List.sum_cons, List.length_cons, change, same] at *
      have := flipLoss (bit w) (guess w)
      omega
  have eq : total (ws.map flip) bit guess = total ws bit guess :=
    perm_sum (perm.map (fun w => loss (bit w) (guess w)))
  omega

theorem budget (xs probes : List A) (nd : xs.Nodup) (m : Nat)
    (cost : A → Nat) (miss : ∀ x ∈ xs, x ∉ probes → m ≤ cost x) :
    xs.length * m ≤ probes.length * m + (xs.map cost).sum := by
  induction xs generalizing probes with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul, List.map_cons, List.sum_cons]
    by_cases e : x ∈ probes
    · have aux : xs.length * m ≤ (probes.erase x).length * m + (xs.map cost).sum := by
        apply ih _ tail
        intro y mem hy
        by_cases eq : y = x
        · subst y
          exact False.elim (fresh mem)
        exact miss y (by simp [mem]) (fun p => hy ((List.mem_erase_of_ne eq).mpr p))
      have len : probes.length = (probes.erase x).length + 1 := by
        rw [List.length_erase_of_mem e]
        have := List.length_pos_of_mem e
        omega
      rw [len, Nat.add_mul, Nat.one_mul]
      omega
    · have := ih probes tail (fun y h => miss y (by simp [h]))
      have := miss x (by simp) e
      omega

/-- Each address includes the shift. A probe of another address must
be insensitive to this flip when that shift is the actual one. -/
theorem batch (xs probes : List A) (nd : xs.Nodup) (ws : List W)
    (bit : A → W → Bool) (flip : A → W → W)
    (answer : A → A → W → Bool) (decode : A → List Bool → Bool × Bool)
    (perm : ∀ x, (ws.map (flip x)).Perm ws)
    (change : ∀ x w, bit x (flip x w) = !bit x w)
    (locality : ∀ x y w, x ≠ y → answer x y (flip x w) = answer x y w) :
    xs.length * ws.length ≤ probes.length * ws.length +
      (xs.map fun x => total ws (bit x)
        (fun w => decode x (probes.map fun y => answer x y w))).sum := by
  apply budget xs probes nd
  intro x _ hx
  apply Nat.le_of_eq
  symm
  apply unseen _ _ _ (flip x) (perm x) (change x)
  intro w
  apply congrArg (decode x)
  apply List.map_congr_left
  intro y hy
  exact locality x y w (fun e => hx (e ▸ hy))

end LinearMatroid.ShiftPairs
