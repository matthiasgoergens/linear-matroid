import LinearMatroid.LaminarScreen

/-! Simultaneous preservation of a specified family of circuits.
R i is the circuit rank. The labels in circuits of rank at most k
are connected by steps within a single such circuit. -/
namespace LinearMatroid.CircuitForest
open LaminarScreen
variable {α ι : Type} (C : ι → Mask α) (R : ι → Nat)

inductive Walk (k : Nat) (x : α) : α → Prop
  | refl : Walk k x x
  | step {y z : α} (i : ι) (small : R i ≤ k) (a : C i y) (b : C i z)
      (path : Walk k x y) : Walk k x z

variable {C R} {k l : Nat} {x y z : α}

theorem append (p : Walk C R k x y) (q : Walk C R k y z) :
    Walk C R k x z := by
  induction q with
  | refl => exact p
  | step i h a b _ ih => exact .step i h a b ih

theorem reverse (p : Walk C R k x y) : Walk C R k y x := by
  induction p with
  | refl => exact .refl
  | step i h a b _ ih => exact append (.step i h b a .refl) ih

theorem lift (kl : k ≤ l) (p : Walk C R k x y) : Walk C R l x y := by
  induction p with
  | refl => exact .refl
  | step i h a b _ ih => exact .step i (Nat.le_trans h kl) a b ih

theorem nested (kl : k ≤ l) (p : Walk C R k x z) (q : Walk C R l y z) :
    Sub (Walk C R k x) (Walk C R l y) :=
  fun _ h => append q (lift kl (append (reverse p) h))

variable (C R) (root : ι → α)

def block (i : ι) : Mask α := Walk C R (R i) (root i)

theorem covers (inside : ∀ i, C i (root i)) (i : ι) :
    Sub (C i) (block C R root i) :=
  fun _ h => .step i (Nat.le_refl _) (inside i) h .refl

theorem laminar (i j : ι) {z : α} (a : block C R root i z)
    (b : block C R root j z) :
    Sub (block C R root i) (block C R root j) ∨
    Sub (block C R root j) (block C R root i) := by
  rcases Nat.le_total (R i) (R j) with h|h
  · exact .inl (nested h a b)
  · exact .inr (nested h b a)

/-- All walks starting at the root of i can only reach enclosing
quotas of rank at most R i. Each such endpoint has a common
enclosing quota with the entire starting circuit. -/
theorem enclose (A : ι → Mask α) (cover : ∀ i, Sub (C i) (A i))
    (lam : ∀ i j x, A i x → A j x → Sub (A i) (A j) ∨ Sub (A j) (A i))
    (inside : ∀ i, C i (root i)) (i : ι) {z : α} (w : block C R root i z) :
    ∃ j, R j ≤ R i ∧ Sub (C i) (A j) ∧ A j z := by
  unfold block at w
  induction w with
  | refl => exact ⟨i, Nat.le_refl _, cover i, cover i _ (inside i)⟩
  | step t h a b _ ih =>
    obtain ⟨j,le,sub,g⟩ := ih
    rcases lam j t _ g (cover t _ a) with u|u
    · exact ⟨t,h,fun _ e => u _ (sub _ e),cover t _ b⟩
    · exact ⟨j,le,sub,u _ (cover t _ b)⟩

theorem necessary (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (A : ι → Mask α) (cover : ∀ i, Sub (C i) (A i))
    (lam : ∀ i j x, A i x → A j x → Sub (A i) (A j) ∨ Sub (A j) (A i))
    (inside : ∀ i, C i (root i)) (rank : ∀ i, M.r (C i) = R i)
    (cap : ∀ i, M.r (A i) ≤ R i) (i : ι) :
    M.r (block C R root i) = R i := by
  have point (x) (hx : block C R root i x) : M.r (add x (C i)) ≤ M.r (C i) := by
    obtain ⟨j,le,s,g⟩ := enclose C R root A cover lam inside i hx
    rw [rank i]
    exact Nat.le_trans (rankMono M xs full (V := A j) (by
      rintro y (e|p)
      · exact e.symm ▸ g
      · exact s y p)) (Nat.le_trans (cap j) le)
  let pool (ys : List α) : Mask α := fun x => C i x ∨ (x ∈ ys ∧ block C R root i x)
  have f (ys : List α) : M.r (pool ys) = R i := by
    induction ys with
    | nil => simpa [pool] using rank i
    | cons x ys ih =>
      by_cases h : block C R root i x
      · have := M.diminish x (C i) (pool ys) (fun _ a => .inl a)
        have := M.step x (pool ys)
        have := point x h
        rw [show pool (x::ys) = add x (pool ys) by
          funext y; simp only [pool,add,List.mem_cons]; grind]
        omega
      · rw [show pool (x::ys) = pool ys by
          funext y; simp only [pool,List.mem_cons]; grind]
        exact ih
  rw [← f xs, show pool xs = block C R root i by
    funext x; simp [pool,full]; exact covers C R root inside i x]

end LinearMatroid.CircuitForest
