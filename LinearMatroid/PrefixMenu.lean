import LinearMatroid.CoarseReplay

/-! Deterministic multiselection from a prefix menu. See PREFIX_MENU.md. -/
namespace LinearMatroid.PrefixMenu

/-- Room sizes and the number of splits in an insertion history. -/
inductive Rooms (b : Nat) : List Nat → Nat → Nat → Prop where
  | init : Rooms b [0] 0 0
  | insert {L R x n k} (prev : Rooms b (L ++ x :: R) n k) :
      Rooms b (L ++ (x+1) :: R) (n+1) k
  | split {L R n k} (prev : Rooms b (L ++ (2*b+1) :: R) n k) :
      Rooms b (L ++ b :: b :: R) n (k+1)

theorem spacing {b n k : Nat} {xs : List Nat} (r : Rooms b xs n k) :
    k * (b+1) ≤ n ∧ (k > 0 → ∀ x ∈ xs, b ≤ x) ∧
    xs.sum + k = n ∧ xs.length = k+1 := by
  induction r with
  | init => simp
  | @insert L R x n k _ ih =>
    simp only [List.sum_append,List.sum_cons,List.length_append,List.length_cons] at *
    refine ⟨by omega,?_,by omega,by omega⟩
    intro pos y mem
    have h := ih.2.1 pos
    simp only [List.mem_append,List.mem_cons] at mem h
    have := h x (by simp)
    grind
  | @split L R n k _ ih =>
    simp only [List.sum_append,List.sum_cons,List.length_append,List.length_cons] at *
    have small (h : k = 0) : L = [] ∧ R = [] := by
      have : L.length = 0 ∧ R.length = 0 := by omega
      simpa using this
    refine ⟨?_,?_,by omega,by omega⟩
    · have lower (ys : List Nat) (h : ∀ x ∈ ys, b ≤ x) :
          ys.length * b ≤ ys.sum := by
        clear ih small
        induction ys with
        | nil => simp
        | cons y ys hy =>
          obtain ⟨a,t⟩ := List.forall_mem_cons.mp h
          have := hy t
          rw [List.length_cons,Nat.succ_mul,List.sum_cons]; omega
      have good : ∀ x ∈ (L ++ (2*b+1) :: R), b ≤ x := by
        by_cases z : k = 0
        · obtain ⟨l,r⟩ := small z
          simp [l,r]; omega
        exact ih.2.1 (by omega)
      have l := lower L (fun x hx => good x (by simp [hx]))
      have r := lower R (fun x hx => good x (by simp [hx]))
      have eq : k = L.length + R.length := by omega
      rw [Nat.succ_mul,Nat.mul_add,Nat.mul_one,eq,Nat.add_mul]; omega
    · intro _ y mem
      by_cases z : k = 0
      · obtain ⟨l,r⟩ := small z
        simp [l,r] at mem; omega
      have h := ih.2.1 (by omega)
      simp only [List.mem_append,List.mem_cons] at mem h
      grind

/-- With at least b labels between consecutive pivots, a size-b
bucket can contain at most one pivot. -/
theorem apart (b x y lo hi : Nat) (gap : x+b < y) (width : hi ≤ lo+b)
    (l : lo ≤ x) (r : y < hi) : False := by omega

/-- Two compatible gaps with another gap strictly between them
would require two pivots in the pending bucket. -/
theorem adjacent (a l r : Nat) (pivot : Nat → Nat)
    (strict : ∀ i j, i < j → pivot i < pivot j)
    (left : ∀ i, i < r → pivot i ≤ a)
    (right : ∀ i, l ≤ i → a ≤ pivot i) : r ≤ l+1 := by
  apply Classical.byContradiction
  intro h
  have := strict l (l+1) (by omega)
  have := left (l+1) (by omega)
  have := right l (by omega)
  omega

/-- There is a gap with at most half the votes strictly to either side.
F i counts votes for gaps strictly below i. -/
theorem median (F : Nat → Nat) (q W : Nat) (start : F 0 = 0)
    (finish : W ≤ 2 * F (q+1)) :
    ∃ i, i ≤ q ∧ 2 * F i ≤ W ∧ W ≤ 2 * F (i+1) := by
  induction q with
  | zero => exact ⟨0,by omega,by omega,finish⟩
  | succ q ih =>
    by_cases h : W ≤ 2 * F (q+1)
    · obtain ⟨i,a,b,c⟩ := ih h
      exact ⟨i,by omega,b,c⟩
    · exact ⟨q+1,Nat.le_refl _,by omega,finish⟩

/-- At most two votes per hypothesis on starting a key. Every
unsuccessful median test at least halves the remaining votes.
A successful test ends a key without a growth charge. -/
inductive Search : Nat → Nat → Nat → Nat → Prop where
  | done (w : Nat) : Search w w 0 0
  | key {v w n k} (u : Nat) (votes : v ≤ 2*u) (rest : Search v w n k) :
      Search u w (n+1) k
  | miss {v w n k} (u : Nat) (half : 2*v ≤ u) (rest : Search v w n k) :
      Search u w n (k+1)
  | keep {v w n k} (u : Nat) (sub : v ≤ u) (rest : Search v w n k) :
      Search u w n k

theorem mass {u v n k : Nat} (s : Search u v n k) : 2^k * v ≤ 2^n * u := by
  induction s with
  | done => exact Nat.le_refl _
  | @key a b n k u h _ ih =>
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans ih (Nat.mul_le_mul_left _ h)
  | @miss a b n k u h _ ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^k),Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left 2 ih) ?_
    rw [← Nat.mul_assoc,Nat.mul_comm 2,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ h
  | keep u h _ ih => exact Nat.le_trans ih (Nat.mul_le_mul_left _ h)

theorem bill {u v n k a : Nat} (s : Search u v n k) (survives : u ≤ 2^a * v)
    (pos : 0 < v) : k ≤ n+a := by
  have h := Nat.le_trans (mass s) (Nat.mul_le_mul_left (2^n) survives)
  rw [← Nat.mul_assoc,← Nat.pow_add] at h
  exact Nat.le_of_not_gt fun e =>
    Nat.not_lt_of_le h (Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by decide : 1 < 2) e) pos)

/-- Over any b consecutive cut positions some cut is cheap enough
to pay its factor out of the total code length in the window. -/
theorem cheapCut (xs : List Nat) (nonempty : xs ≠ []) :
    ∃ x ∈ xs, xs.length * x ≤ xs.sum := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases z : xs = []
    · simp [z]
    obtain ⟨y,mem,h⟩ := ih z
    by_cases le : x ≤ y
    · have := Nat.mul_le_mul_left xs.length le
      exact ⟨x,by simp,by rw [List.length_cons,Nat.succ_mul,List.sum_cons]; omega⟩
    · exact ⟨y,by simp [mem],by rw [List.length_cons,Nat.succ_mul,List.sum_cons]; omega⟩

open CoarseReplay

/-- One correction per label suffices even for mutually inconsistent
prefix guesses. No uniform bound on the errors at individual cuts. -/
theorem corrections {α β : Type} (labels : List α) (cuts : List β)
    (truth guess : α → β → Bool) :
    (labels.map (delta cuts truth guess)).sum ≤
      (cuts.map fun c => labels.countP (fun x => truth x c != guess x c)).sum := by
  induction labels with
  | nil =>
    have h : ([] : List α).map (delta cuts truth guess) = [] := rfl
    rw [h,List.sum_nil]; exact Nat.zero_le _
  | cons x rest ih =>
    have eq (cs : List β) :
        (cs.map fun c => (x::rest).countP (fun y => truth y c != guess y c)).sum =
        cs.countP (fun c => truth x c != guess x c) +
        (cs.map fun c => rest.countP (fun y => truth y c != guess y c)).sum := by
      induction cs with
      | nil => rfl
      | cons c cs rec =>
        rw [List.map_cons,List.sum_cons,rec,List.map_cons,List.sum_cons,
            List.countP_cons,List.countP_cons]
        omega
    rw [eq,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (one cuts truth guess x) ih

end LinearMatroid.PrefixMenu
