import LinearMatroid.CountCover

/-! Integrate a symmetric table of nonnegative exchange amounts twice.
All keys may occur in the traversal more than once. -/
namespace LinearMatroid.IntegrateDrops
open CountRepair CountCover
variable {α : Type}

structure Field (α : Type) where
  w : Mask α → α → Nat
  zero : ∀ S x, S x → w S x = 0
  diamond : ∀ S x y, w S x + w (add x S) y = w S y + w (add y S) x

def path (F : Field α) (S : Mask α) : List α → Nat
  | [] => 0
  | x :: xs => F.w S x + path F (add x S) xs

theorem start (F : Field α) (x : α) (xs : List α) (inside : x ∈ xs) (S : Mask α) :
    path F S xs = F.w S x + path F (add x S) xs := by
  induction xs generalizing S with
  | nil => simp at inside
  | cons y ys ih =>
    rcases List.mem_cons.mp inside with eq | mem
    · subst y
      simp only [path,F.zero _ x (show add x S x from Or.inl rfl),
        show add x (add x S) = add x S by funext z; simp [add]]
      omega
    · rw [path,path,ih mem,show add x (add y S) = add y (add x S) by
        funext z; simp [add,or_left_comm]]
      have := F.diamond S x y
      omega

/-- For fixed x, d x is the drop table along the other keys. Extend
it by ignoring insertions of x, even when x is already present. -/
structure Drops (α : Type) where
  d : α → Field α
  ignore : ∀ x S, (d x).w S x = 0
  symm : ∀ x y S, ¬ S x → ¬ S y → (d x).w S y = (d y).w S x

structure Keys (α : Type) where
  xs : List α
  full : ∀ x, x ∈ xs

variable (D : Drops α) (K : Keys α)
open Classical
noncomputable section

def rate (S : Mask α) (x : α) := if S x then 0 else path (D.d x) S K.xs

theorem drop (S : Mask α) (x y : α) (off : ¬ S x) (ne : x ≠ y) :
    rate D K S x = (D.d x).w S y + rate D K (add y S) x := by
  have a : ¬add y S x := fun h => h.elim ne off
  simp only [rate,off,a,ite_false]
  exact start _ _ _ (K.full y) S

def marginal : Field α where
  w := rate D K
  zero S x h := by simp [rate,h]
  diamond S x y := by
    by_cases e : x = y
    · subst y; rfl
    by_cases a : S x
    · have t : add x S = S := by funext i; unfold add; grind
      have b : add y S x := Or.inr a
      rw [t]; simp [rate,a,b]
    by_cases b : S y
    · have t : add y S = S := by funext i; unfold add; grind
      have c : add x S y := Or.inr b
      rw [t]; simp [rate,b,c]
    have := drop D K S x y a e
    have := drop D K S y x b (Ne.symm e)
    have := D.symm x y S a b
    omega

theorem extend {A B : Mask α} (h : Sub A B) (S : Mask α → Nat)
    (step : ∀ X x, ¬ X x → S X ≤ S (add x X)) (K : Keys α) :
    S A ≤ S B := by
  suffices aux : ∀ xs : List α, ∀ U, Sub U B → (∀ x, B x → ¬ U x → x ∈ xs) →
      S U ≤ S B from aux K.xs A h (fun x _ _ => K.full x)
  intro xs
  induction xs with
  | nil =>
    intro U sub all
    have : U = B := by funext x; specialize sub x; specialize all x; simp at all; grind
    rw [this]; exact Nat.le_refl _
  | cons x xs ih =>
    intro U sub all
    by_cases a : B x ∧ ¬ U x
    · apply Nat.le_trans (step U x a.2)
      exact ih _ (fun z t => t.elim (fun e => e.symm ▸ a.1) (sub z))
        (fun z hz t => (List.mem_cons.mp (all z hz (fun h => t (.inr h)))).resolve_left
          (fun e => t (.inl e)))
    · exact ih U sub (fun z hz t => (List.mem_cons.mp (all z hz t)).resolve_left
        (fun e => a (e ▸ And.intro hz t)))

def remCost (A : Mask α) := path (marginal D K) A K.xs

theorem advance (A : Mask α) (x : α) :
    remCost D K A = rate D K A x + remCost D K (add x A) :=
  start (marginal D K) x _ (K.full x) A

theorem decreasing {A B : Mask α} (sub : Sub A B) :
    remCost D K B ≤ remCost D K A := by
  have t := extend sub (fun X => remCost D K B - remCost D K X)
    (fun X x _ => by have := advance D K X x; omega) K
  omega

theorem rates {A B : Mask α} (sub : Sub A B) (x : α) :
    rate D K B x ≤ rate D K A x := by
  have t := extend sub (fun X => rate D K B x - rate D K X x)
    (fun X y _ => by
      by_cases a : X x
      · simp [rate,a,show add y X x from Or.inr a]
      by_cases e : x = y
      · subst y
        simp [rate,show add x X x from Or.inl rfl]
      have := drop D K X x y a e
      omega) K
  omega

def empty : Mask α := fun _ => False

def poly : Poly α where
  f A := remCost D K empty - remCost D K A
  zero := Nat.sub_self _
  mono A B hab := Nat.sub_le_sub_left (decreasing D K hab) _
  sub A B := by
    let I : Mask α := fun i => A i ∧ B i
    let U := fun S : Mask α => fun i => S i ∨ B i
    let h S := remCost D K S - remCost D K (U S)
    have a := extend (show Sub I A from fun _ e => e.1) (fun X => h A - h X)
      (fun X x _ => by
        have := rates D K (show Sub X (U X) from fun _ t => Or.inl t) x
        have := advance D K X x
        have e := advance D K (U X) x
        rw [show add x (U X) = U (add x X) by funext z; simp [U,add,or_assoc]] at e
        unfold h
        omega) K
    unfold h at a
    rw [show U I = B by funext z; unfold U I; grind] at a
    have := decreasing D K (show Sub I B from fun _ e => e.2)
    have := decreasing D K (show Sub empty A from fun _ e => False.elim e)
    have := decreasing D K (show Sub empty B from fun _ e => False.elim e)
    have := decreasing D K (show Sub empty I from fun _ e => False.elim e)
    have := decreasing D K (show Sub empty (U A) from fun _ e => False.elim e)
    change remCost D K empty - remCost D K I + (remCost D K empty - remCost D K (U A)) ≤ _
    omega

theorem recover (S : Mask α) (x : α) :
    inc (poly D K) x S = rate D K S x := by
  have := decreasing D K (show Sub empty S from fun _ e => False.elim e)
  have := advance D K S x
  simp only [inc,poly]
  omega

theorem square (S : Mask α) (x y : α) (off : ¬ S x) (ne : x ≠ y) :
    inc (poly D K) x S = (D.d x).w S y + inc (poly D K) x (add y S) := by
  rw [recover,recover]
  exact drop D K S x y off ne

end
end LinearMatroid.IntegrateDrops

namespace LinearMatroid.IntegrateDrops

/-- The four-key example. The a and d paths force contradictory
requirements on their shared square if both budgets are tight. -/
theorem gap (a ab abd d da dab db dbc : Nat)
    (a₁ : a > ab) (a₂ : abd ≥ 1)
    (d₁ : d > da) (d₂ : da > dab) (d₃ : db > dbc) (d₄ : dbc ≥ 1)
    (shared : ab + dab = abd + db) :
    a + d ≥ 6 := by omega

end LinearMatroid.IntegrateDrops
