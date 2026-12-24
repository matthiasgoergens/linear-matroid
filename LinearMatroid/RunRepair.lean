import LinearMatroid.SplitCharge

/-! Every homogeneous interval is terminal. Count transitions in the
unknown sequence of solver names and derive the median repair bound. -/
namespace LinearMatroid.RunRepair
open SplitCharge
variable {α : Type} [DecidableEq α]

def switches : List α → Nat
  | [] => 0
  | [_] => 0
  | x::y::xs => (if x = y then 0 else 1) + switches (y::xs)

theorem append (l r : List α) :
    switches l + switches r ≤ switches (l ++ r) := by
  induction l with
  | nil => simp [switches]
  | cons x l ih =>
    cases l with
    | nil =>
      cases r with
      | nil => simp [switches]
      | cons => simp [switches]
    | cons y t =>
      simp only [List.cons_append,switches] at ih ⊢
      omega

theorem constant (x : α) (t : List α) (zero : switches (x::t) = 0) :
    ∀ y ∈ t, x = y := by
  induction t generalizing x with
  | nil => simp
  | cons z t ih =>
    simp only [switches] at zero
    by_cases e : x = z
    · subst x
      simp; exact ih z (by omega)
    · simp [e] at zero

theorem small (xs : List α) : switches xs ≤ xs.length := by
  induction xs with
  | nil => simp [switches]
  | cons x t ih =>
    cases t with
    | nil => simp [switches]
    | cons y t => simp only [switches,List.length_cons] at ih ⊢; split <;> omega

/-- A failed call has some prefix for which its first solver lacks
rank equality. Its name therefore differs from the first one. -/
inductive Trace (α : Type) : List α → Nat → Prop where
  | done (xs) : Trace α xs 0
  | split {x y : α} {t l r : List α} {u v : Nat}
      (diff : x ≠ y) (mem : y ∈ t) (cut : x::t = l ++ r)
      (left : 2*l.length ≤ (x::t).length+1)
      (right : 2*r.length ≤ (x::t).length+1)
      (a : Trace α l u) (b : Trace α r v) :
      Trace α (x::t) ((x::t).length+u+v)

theorem account {xs : List α} {w : Nat} (tree : Trace α xs w) :
    Calls xs.length (switches xs) w := by
  induction tree with
  | done => exact .done _ _
  | @split x y t l r u v diff mem cut left right _ _ ih jh =>
    have nz : switches (x::t) ≠ 0 := fun h => diff (constant x t h y mem)
    have len := List.length_pos_of_mem mem
    exact .split (by simp; omega) (by omega) left right
      (by simp [cut]) (by rw [cut]; exact append l r) ih jh

theorem cost {xs : List α} {w : Nat} (tree : Trace α xs w) :
    w ≤ ((switches xs).log2 + 7)*xs.length :=
  logarithmic (account tree) (small xs)

/-- At a true win missed by the prediction, the preceding prefix count
must be too high. This charges one *distinct* disagreement per miss. -/
structure Step where
  actual : Nat
  guessed : Nat
  win : Bool
  guess : Bool
  dominates : actual + win.toNat ≤ guessed + guess.toNat

def missed (s : Step) : Nat := if s.win && !s.guess then 1 else 0
def error (s : Step) : Nat := if s.actual < s.guessed then 1 else 0

theorem noisy (steps : List Step) :
    (steps.map missed).sum ≤ (steps.map error).sum := by
  induction steps with
  | nil => simp
  | cons s t ih =>
    have h : missed s ≤ error s := by
      obtain ⟨a,b,w,g,h⟩ := s
      cases w <;> cases g <;> simp [missed,error] at *
      change a + 1 ≤ b + 0 at h
      simp [show a < b by omega]
    simp only [List.map,List.sum_cons]
    exact Nat.add_le_add h ih

end LinearMatroid.RunRepair
