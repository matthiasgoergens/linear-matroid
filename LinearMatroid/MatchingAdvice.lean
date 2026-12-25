import LinearMatroid.DecodeBound

/-! A transcript must pay for predicting independent bits, even if
the decoder sees the correct prefix before guessing each bit. -/
namespace LinearMatroid.MatchingAdvice
open ForestCount DecodeBound
abbrev Bits := List Bool
abbrev Forecast := Bits → Bool

def errors (f : Forecast) : Bits → Nat
  | [] => 0
  | x :: xs => (if f [] = x then 0 else 1) + errors (fun p => f (x :: p)) xs

def reward (f : Forecast) : Bits → Nat
  | [] => 1
  | x :: xs => (if f [] = x then 2 else 1) * reward (fun p => f (x :: p)) xs

theorem balance (f : Forecast) (xs : Bits) :
    reward f xs * 2 ^ errors f xs = 2 ^ xs.length := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [reward,errors,Nat.pow_add,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_mul_mul_comm, ih]
    split <;> simp [Nat.mul_comm]

def mass {α : Type} (l : List α) (g : α → Nat) := (l.map g).sum

theorem budget (m : Nat) (f : Forecast) : mass (words m) (reward f) = 3 ^ m := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    have part (b : Bool) :
        mass ((words m).map (b :: ·)) (reward f) =
        (if f [] = b then 2 else 1) * 3 ^ m := by
      rw [← ih (fun p => f (b :: p))]
      generalize words m = l
      induction l with
      | nil => simp [mass]
      | cons a l h =>
        simp only [mass,List.map_cons,List.sum_cons,reward,Nat.mul_add] at *
        rw [h]
    rw [words, show ∀ a b : List Bits, mass (a ++ b) (reward f) =
      mass a (reward f) + mass b (reward f) by intros; simp [mass], part, part, Nat.pow_succ]
    cases e : f [] <;> simp <;> omega

theorem swap {α β : Type} (l : List α) (s : List β) (f : α → β → Nat) :
    mass l (fun a => mass s (f a)) = mass s (fun b => mass l (fun a => f a b)) := by
  induction l with
  | nil =>
    induction s with
    | nil => rfl
    | cons b s ih => simp only [mass,List.map_nil,List.sum_nil,List.map_cons,List.sum_cons] at *; omega
  | cons a l ih =>
    unfold mass at *
    rw [List.map_cons,List.sum_cons,ih]
    clear ih
    induction s with
    | nil => simp
    | cons b s ih => simp only [List.map_cons,List.sum_cons] at *; omega

theorem member {α : Type} (g : α → Nat) (l : List α) (a : α) (h : a ∈ l) :
    g a ≤ mass l g := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [mass,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem const_mass {α : Type} (g : α → Nat) (l : List α) (k : Nat)
    (h : ∀ x, g x = k) : mass l g = l.length * k := by
  induction l with
  | nil => simp [mass]
  | cons a l ih => unfold mass at *; rw [List.map_cons,List.sum_cons,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem full (m : Nat) (x : Bits) (hx : x ∈ words m) : x.length = m := by
  induction m generalizing x with
  | zero => simp [words] at hx; simp [hx]
  | succ m ih =>
    rw [words,List.mem_append] at hx
    rcases hx with h | h <;> obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h <;>
      rw [List.length_cons,ih y hy]

def bill (tr : Bits → Bits) (g : Bits → Forecast) (x : Bits) :=
  (tr x).length + errors (g (tr x)) x

theorem trade (m k : Nat) (tr : Bits → Bits) (g : Bits → Forecast) :
    2^m * (2^m * k) ≤ 2^m * mass (words m) (bill tr g) +
      (k * 2^k) * (2^(k+1) * 3^m) := by
  let pot := fun x => mass (shortWords k) (fun t => reward (g t) x)
  have total : mass (words m) pot ≤ 2^(k+1) * 3^m := by
    unfold pot
    rw [swap (words m) (shortWords k) (fun x t => reward (g t) x),
      const_mass _ _ (3^m) (fun t => budget m (g t))]
    exact Nat.mul_le_mul_right _ (shortWords_length k)
  have one (x : Bits) (hx : x ∈ words m) :
      2^m * k ≤ 2^m * bill tr g x + k * 2^k * pot x := by
    by_cases big : k ≤ bill tr g x
    · exact Nat.le_trans (Nat.mul_le_mul_left _ big) (Nat.le_add_right _ _)
    unfold bill at big
    have r := member (fun t => reward (g t) x) (shortWords k) (tr x)
      (shortWords_mem k _ (by omega))
    have e := Nat.pow_le_pow_right (n := 2) (by omega)
      (show errors (g (tr x)) x ≤ k by omega)
    have t : 2^m ≤ pot x * 2^k := by
      rw [← full m x hx, ← balance (g (tr x)) x]
      exact Nat.mul_le_mul r e
    apply Nat.le_trans (Nat.mul_le_mul_right k t)
    rw [Nat.mul_comm _ k, Nat.mul_comm (pot x), ← Nat.mul_assoc]
    exact Nat.le_add_left _ _
  have many (l : List Bits) (sub : l ⊆ words m) :
      l.length * (2^m * k) ≤ 2^m * mass l (bill tr g) + k * 2^k * mass l pot := by
    induction l with
    | nil => simp [mass]
    | cons x l ih =>
      have a := one x (sub (by simp))
      have b := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      unfold mass at *
      rw [List.length_cons, Nat.succ_mul, List.map_cons, List.map_cons, List.sum_cons,
        List.sum_cons, Nat.mul_add, Nat.mul_add]
      omega
  have all := many (words m) (fun _ h => h)
  rw [size] at all
  exact Nat.le_trans all (Nat.add_le_add_left (Nat.mul_le_mul_left _ total) _)

private theorem discount (k : Nat) (hk : 0 < k) :
    2 * (k * 2^k * (2^(k+1) * 3^(16*k))) ≤ 2^(16*k) * (2^(16*k) * k) := by
  have h := Nat.pow_le_pow_left
    (show 4 * (2 * 2 * 3^16) ≤ 2^16 * 2^16 by decide) k
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow] at h
  have c : 4 ≤ 4^k := Nat.pow_le_pow_right (n := 4) (i := 1) (by decide) hk
  have z := Nat.mul_le_mul_right k (Nat.le_trans (Nat.mul_le_mul_right _ c) h)
  rw [Nat.pow_succ, Nat.pow_mul, Nat.pow_mul]
  rw [show 4 = 2 * 2 by rfl] at z
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at z ⊢
  exact z

/-- Under uniform independent bits the average transcript length plus
the average number of causal prediction errors is at least m/32. -/
theorem cost (k : Nat) (hk : 0 < k) (tr : Bits → Bits) (g : Bits → Forecast) :
    2^(16*k) * k ≤ 2 * mass (words (16*k)) (bill tr g) := by
  have h := trade (16*k) k tr g
  have a := discount k hk
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(16*k) from Nat.pow_pos (by decide))
  rw [Nat.mul_left_comm _ 2]
  omega

end LinearMatroid.MatchingAdvice
