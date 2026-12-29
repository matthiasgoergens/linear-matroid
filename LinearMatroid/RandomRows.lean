import LinearMatroid.PrefixRows
import LinearMatroid.ReleaseAlignment
import LinearMatroid.PortSorting

/-! Matching pivots to winners. Row lists run in deletion order.
For one price cut P an assigned winner is late exactly when its
pivot raises rank over P and all later pivots. -/
namespace LinearMatroid.RandomRows
open Classical PrefixRows Freeze PortSorting
noncomputable section
variable {α : Type}

def late (M : Rank α) (P : Mask α) (x : α) (t : List α) :=
  M.r (join P (rows t)) < M.r (add x (join P (rows t)))

theorem bill (M : Rank α) (P E : Mask α) (xs : List α) :
    M.r P + tally (fun x t => E x ∧ late M P x t) xs ≤
      M.r (LocalOrder.pool P E xs) := by
  have le : tally (fun x t => E x ∧ late M P x t) xs ≤
      tally (LocalOrder.pick M P E) xs := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have imp : E x ∧ late M P x t → LocalOrder.pick M P E x t :=
        fun h => ⟨h.1,Rank.smaller (fun _ u => Or.imp_right And.left u) h.2⟩
      simp only [tally]
      split <;> split <;> first | omega | grind
  have := LocalOrder.total M P E xs
  omega

/-- If the free prefix count stays constant during one release,
the row is selected by reverse greedy over P, and conversely. -/
theorem lateTest (M : Rank α) (P : Mask α) (x : α) (t : List α)
    (before after : Nat)
    (a : t.length + 1 + before = M.r (join P (rows (x::t))))
    (b : t.length + after = M.r (join P (rows t))) :
    late M P x t ↔ before = after := by
  rw [show join P (rows (x::t)) = add x (join P (rows t)) by
    funext y; simp [join,rows,add,or_left_comm]] at a
  have := M.step x (join P (rows t))
  unfold late
  omega

def marks (f : Mask α) (xs : List α) := total xs (fun x => if f x then 1 else 0)

theorem charge (M : Rank α) (P E L : Mask α) (xs : List α)
    (path : ∀ x t, (∃ a, xs = a ++ x::t) → (L x ↔ late M P x t)) :
    M.r P + marks (fun x => E x ∧ L x) xs ≤ M.r (LocalOrder.pool P E xs) := by
  have eq : marks (fun x => E x ∧ L x) xs =
      tally (fun x t => E x ∧ late M P x t) xs := by
    induction xs with
    | nil => rfl
    | cons x t ih =>
      have p := path x t ⟨[],rfl⟩
      have q := ih (by
        intro y s h
        obtain ⟨a,e⟩ := h
        exact path y s ⟨x::a,by simp [e]⟩)
      simp only [marks,total,List.map_cons,List.sum_cons,tally] at q ⊢
      by_cases h : E x <;> by_cases g : L x <;> simp [h,g,← p,q]
  rw [eq]
  exact bill M P E xs

theorem mismatch (xs : List α) (E : Mask α) (p q : α → Nat) (k : Nat)
    (sz : marks E xs = k)
    (a : marks (fun x => p x < k) xs = k)
    (b : marks (fun x => q x < k) xs = k) :
    total xs (fun x => apart (p x) (q x) k) ≤
      2 * (marks (fun x => E x ∧ ¬ p x < k) xs + marks (fun x => E x ∧ ¬ q x < k) xs) := by
  suffices aux : total xs (fun x => apart (p x) (q x) k) + 2 * marks E xs ≤
      marks (fun x => p x < k) xs + marks (fun x => q x < k) xs +
      2 * (marks (fun x => E x ∧ ¬ p x < k) xs + marks (fun x => E x ∧ ¬ q x < k) xs) by omega
  clear sz a b
  induction xs with
  | nil => simp [marks,total]
  | cons x t ih =>
    simp only [marks,total,List.map_cons,List.sum_cons] at *
    by_cases e : E x <;> by_cases h : p x < k <;> by_cases g : q x < k <;>
      simp [apart,e,h,g] at ih ⊢ <;> omega

def dist (i j : Nat) := i-j + (j-i)

theorem distance (xs : List α) (p q : α → Nat) (r : Nat) (w : Nat → Nat)
    (bound : ∀ x, p x < r ∧ q x < r)
    (cross : ∀ k < r, total xs (fun x => apart (p x) (q x) k) ≤ 4*w k) :
    total xs (fun x => dist (p x) (q x)) ≤ 4 * total (List.range r) w := by
  have eq : (fun x => dist (p x) (q x)) =
      fun x => total (List.range r) (apart (p x) (q x)) := by
    funext x
    rw [interval]
    have := bound x
    unfold dist
    omega
  rw [eq, transpose xs (List.range r) (fun x => apart (p x) (q x))]
  suffices ∀ ys : List Nat, (∀ k ∈ ys, k < r) →
      total ys (fun k => total xs (fun x => apart (p x) (q x) k)) ≤ 4 * total ys w from
    this _ (fun _ m => List.mem_range.mp m)
  intro ys
  induction ys with
  | nil => simp [total]
  | cons k t ih =>
    intro h
    have := cross k (h k (by simp))
    have z := ih (fun i m => h i (by simp [m]))
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

/-- Two complete assignment paths on the same rows. For each cut the
two deletion scans can have completely different orders. -/
theorem pathBound (M : Rank α) (xs ys : List α) (perm : xs.Perm ys)
    (p q : α → Nat) (r : Nat) (w : Nat → Nat)
    (bound : ∀ x, p x < r ∧ q x < r)
    (cuts : ∀ k < r, ∃ P E : Mask α,
      marks E xs = k ∧ marks (fun x => p x < k) xs = k ∧
      marks (fun x => q x < k) xs = k ∧
      M.r (LocalOrder.pool P E xs) ≤ M.r P + w k ∧
      (∀ x t, (∃ a, xs = a ++ x::t) → (¬ p x < k ↔ late M P x t)) ∧
      (∀ x t, (∃ a, ys = a ++ x::t) → (¬ q x < k ↔ late M P x t))) :
    total xs (fun x => dist (p x) (q x)) ≤ 4 * total (List.range r) w := by
  apply distance xs p q r w bound
  intro k hk
  obtain ⟨P,E,sz,a,b,gap,u,v⟩ := cuts k hk
  have h := mismatch xs E p q k sz a b
  have c := charge M P E (fun x => ¬ p x < k) xs u
  have d := charge M P E (fun x => ¬ q x < k) ys v
  have eq : LocalOrder.pool P E ys = LocalOrder.pool P E xs := by
    funext x; simp only [LocalOrder.pool,seen,perm.mem_iff]
  have same (L : Mask α) : marks L xs = marks L ys :=
    (perm.map (fun x => if L x then 1 else 0)).sum_nat
  rw [eq,← same] at d
  omega

private theorem far (i : Nat) (xs : List Nat) (nd : xs.Nodup) (pos : 0 < xs.length) :
    ∃ x ∈ xs, xs.length ≤ 2 * dist x i + 1 := by
  apply Classical.byContradiction
  intro no
  have two : 2 ≤ xs.length := by
    cases xs with
    | nil => simp at pos
    | cons x t =>
      have u : (x::t).length > 2 * dist x i + 1 := Nat.lt_of_not_ge (fun g => no ⟨x,by simp,g⟩)
      omega
  let d := (xs.length - 2) / 2
  have sub : xs ⊆ List.range' (i-d) (2*d+1) := by
    intro x m
    have h : xs.length > 2 * dist x i + 1 := Nat.lt_of_not_ge (fun g => no ⟨x,m,g⟩)
    unfold dist at h
    unfold d
    rw [List.mem_range']
    refine ⟨x - (i - (xs.length - 2)/2),by omega,?_⟩
    rw [Nat.one_mul]
    omega
  have z := nd.length_le_of_subset sub
  rw [List.length_range'] at z
  unfold d at z
  omega

/-- Conditional on a group, a uniform pivot pays for its whole size.
The sum clears the denominator of the choice. -/
theorem spread (i : Nat) (xs : List Nat) (nd : xs.Nodup) :
    xs.length * xs.length ≤ xs.length + 4 * total xs (fun j => dist j i) := by
  by_cases h : xs.length = 0
  · simp [h]
  obtain ⟨x,m,v⟩ := far i xs nd (by omega)
  have e := List.perm_cons_erase m
  have len := e.length_eq
  rw [List.length_cons] at len
  have z := spread i (xs.erase x) (nd.erase x)
  have pay := (e.map (fun j => dist j i)).sum_nat
  simp only [List.map_cons,List.sum_cons] at pay
  unfold total at *
  rw [pay,len,Nat.succ_mul,Nat.mul_succ]
  omega
termination_by xs.length
decreasing_by simp only [List.length_cons] at len; omega

end
end LinearMatroid.RandomRows
