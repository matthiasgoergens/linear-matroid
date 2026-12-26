import LinearMatroid.Promotion

/-! An exact local dual for joint promotions. -/
namespace LinearMatroid.JointPrice
open Promotion Freeze Classical
variable {α : Type} (M : Rank α) (D : Mask α) (R : α → Mask α)

structure Price (f : Mask α → Nat) : Prop where
  mono : ∀ {S T}, Sub S T → f S ≤ f T
  charge : ∀ x S, D x → Sub (R x) S → M.r S < M.r (add x S) → f S < f (add x S)

theorem sound {f : Mask α → Nat} (h : Price M D R f)
    {l : List α} (u : Run M D R l) : l.length ≤ f (past R l) := by
  induction u with
  | nil => simp
  | @cons x t _ d win ih =>
    have a := h.mono (T := join (past R t) (R x)) (S := past R t)
      (fun _ w => .inl w)
    have b := h.charge x _ d (fun _ w => .inr w) win
    have c : Sub (add x (join (past R t) (R x))) (past R (x::t)) := by
      simp only [Sub,add,join,past,List.mem_cons]
      grind
    exact Nat.le_trans (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt
      (Nat.le_trans ih a) b)) (h.mono c)

private theorem maximum (P : Nat → Prop) (h : P 0) (t : Nat) :
    ∃ m, P m ∧ ∀ i, i ≤ t → P i → i ≤ m := by
  induction t with
  | zero => exact ⟨0,h,fun _ hi _ => hi⟩
  | succ t ih =>
    by_cases e : P (t+1)
    · exact ⟨_,e,fun _ hi _ => hi⟩
    obtain ⟨m,a,b⟩ := ih
    refine ⟨m,a,fun i hi p => b i ?_ p⟩
    have : i ≠ t+1 := fun he => e (he ▸ p)
    omega

theorem dual (b : Nat) :
    (∀ l, Run M D R l → l.length ≤ b) ↔
      ∃ f, Price M D R f ∧ f allItems ≤ b := by
  constructor
  · intro h
    let P := fun S k => ∃ l, Run M D R l ∧ Sub (past R l) S ∧ l.length = k
    have z (S) : P S 0 := ⟨[],.nil,by simp [Sub,past],rfl⟩
    let f := fun S => (maximum (P S) (z S) b).choose
    have spec (S) : P S (f S) ∧ ∀ i, i ≤ b → P S i → i ≤ f S :=
      (maximum (P S) (z S) b).choose_spec
    refine ⟨f,⟨?_,?_⟩,?_⟩
    · intro S T a
      obtain ⟨l,u,s,e⟩ := (spec S).1
      rw [← e]
      exact (spec T).2 _ (h _ u) ⟨l,u,fun x w => a x (s x w),rfl⟩
    · intro x S d a win
      obtain ⟨l,u,s,e⟩ := (spec S).1
      have inc : Sub (join (past R l) (R x)) S :=
        fun y w => Or.elim w (s y) (a y)
      have v : Run M D R (x::l) := .cons u d (Rank.smaller inc win)
      have p : Sub (past R (x::l)) (add x S) := by
        simp only [Sub,past,List.mem_cons,add] at s ⊢
        unfold Sub at a
        grind
      rw [← e]
      exact (spec _).2 _ (h _ v) ⟨_,v,p,rfl⟩
    · obtain ⟨l,u,_,e⟩ := (spec allItems).1
      exact e ▸ h _ u
  · rintro ⟨f,h,c⟩ l u
    exact Nat.le_trans (sound M D R h u)
      (Nat.le_trans (h.mono (fun _ _ => trivial)) c)

/-- Summed inequalities over the five rotations, with a common denominator
cleared. A,B,C,E,F are sums on singletons, edges, diagonals, consecutive
triples and four-sets. G is the price on the entire pentagon. -/
theorem pentagon (A B C E F G w : Nat)
    (diag : 2*A ≤ C) (pay : C + w ≤ E)
    (edges : 2*B ≤ E+A) (triples : 2*E ≤ F+B)
    (last : F + w ≤ 5*G) : w + A ≤ 2*G := by omega

/-- If each block needs half the sum of its child costs, the total leaf
demand is at most 2^k times the root cost. -/
theorem amplification (cost : Nat → Nat)
    (step : ∀ k, cost (k+1) ≤ 2 * cost k) (k : Nat) :
    cost k ≤ 2^k * cost 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^k),Nat.mul_assoc]
    exact Nat.le_trans (step k) (Nat.mul_le_mul_left 2 ih)

theorem threshold (blocks den selected price : Nat)
    (charged : selected * den ≤ 2^5 * price) :
    selected * den ≤ 96 * price ∧
    96 * (2^5 * blocks) + 53 * blocks = 5^5 * blocks := by
  simp only [show (2:Nat)^5 = 32 by decide, show (5:Nat)^5 = 3125 by decide] at *; omega

end LinearMatroid.JointPrice
