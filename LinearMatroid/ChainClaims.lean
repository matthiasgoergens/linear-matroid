import Std

/-! Pooled search for certificates on sorted chains. -/
namespace LinearMatroid.ChainClaims
open Classical
noncomputable section
variable {α β : Type}

def price (w : α → Nat) (xs : List α) := (xs.map w).sum

theorem invariant (w : α → Nat) {xs ys : List α} (h : xs.Perm ys) :
    price w xs = price w ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [price] at *; omega
  | swap => simp [price]; omega
  | trans _ _ a b => exact a.trans b

/-- The histogram of endpoints determines all separately optimal claims. -/
theorem histogram (w : α → Nat) (rows : List β) (f g : β → List α)
    (best : ∀ i ∈ rows, f i ≠ g i → price w (f i) < price w (g i))
    (same : (rows.flatMap f).Perm (rows.flatMap g)) : ∀ i ∈ rows, f i = g i := by
  have h := invariant w same
  suffices ∀ l : List β, l ⊆ rows →
      price w (l.flatMap f) ≤ price w (l.flatMap g) ∧
      (price w (l.flatMap f) = price w (l.flatMap g) → ∀ i ∈ l, f i = g i) from
    (this rows (fun _ m => m)).2 h
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    intro s
    obtain ⟨u,v⟩ := ih (fun _ m => s (.tail _ m))
    have b := best i (s (.head _))
    simp only [List.flatMap_cons,price,List.map_append,List.sum_append,
      List.forall_mem_cons] at *
    by_cases eq : f i = g i
    · rw [eq]
      exact ⟨by omega,fun e => ⟨rfl,v (by omega)⟩⟩
    · specialize b eq
      exact ⟨by omega,fun e => by omega⟩

def count (xs : List α) (p : α → Prop) :=
  (xs.filter fun x => decide (p x)).length

theorem mono (xs : List α) {p q : α → Prop} (le : ∀ x ∈ xs, p x → q x) :
    count xs p ≤ count xs q := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have a := ih fun y m => le y (.tail _ m)
    have b := le x (.head _)
    unfold count at *
    by_cases u : p x <;> by_cases v : q x <;> simp [u,v] <;> grind

theorem join (pool : List α) (p q : α → Prop) :
    count pool (fun x => p x ∨ q x) ≤ count pool p + count pool q := by
  induction pool with
  | nil => simp [count]
  | cons x xs h =>
    unfold count at *
    by_cases u : p x <;> by_cases v : q x <;> simp [u,v] at * <;> omega

/-- A list of tests covers the pool. One removes a large fraction. -/
theorem heavy (pool : List α) (tests : List β) (hit : β → α → Prop)
    (cover : ∀ x ∈ pool, ∃ i ∈ tests, hit i x) (pos : 0 < pool.length) :
    ∃ i ∈ tests, pool.length ≤ tests.length * count pool (hit i) := by
  have union (l : List β) :
      count pool (fun x => ∃ i ∈ l, hit i x) ≤ (l.map fun i => count pool (hit i)).sum := by
    induction l with
    | nil =>
      unfold count
      rw [List.filter_eq_nil_iff.mpr (by simp)]
      simp
    | cons i l ih =>
      rw [List.map_cons,List.sum_cons]
      exact Nat.le_trans (mono pool (fun x _ h => by simpa using h))
        (Nat.le_trans (join pool (hit i) (fun x => ∃ j ∈ l, hit j x)) (Nat.add_le_add_left ih _))
  have t := union tests
  have all : count pool (fun x => ∃ i ∈ tests, hit i x) = pool.length := by
    unfold count
    congr 1; apply List.filter_eq_self.mpr; intro x m; simp [cover x m]
  rw [all] at t
  apply Classical.byContradiction
  intro bad
  have less (l : List β) (s : l ⊆ tests) :
      tests.length * (l.map fun i => count pool (hit i)).sum ≤ l.length * (pool.length - 1) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have a := ih fun _ m => s (.tail _ m)
      have b : ¬pool.length ≤ tests.length * count pool (hit i) :=
        fun h => bad ⟨i,s (.head _),h⟩
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.add_mul,Nat.one_mul]
      omega
  have z := Nat.le_trans (Nat.mul_le_mul_left tests.length t) (less tests fun _ m => m)
  cases tests with
  | nil => obtain ⟨x,h⟩ := List.exists_mem_of_ne_nil pool (by intro e; simp [e] at pos); simpa using cover x h
  | cons i l => exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left (by omega) (by simp)) z

/-- Each endpoint in a claim can meet one chain. Representatives
from distinct chains charge different endpoints. -/
theorem budget (pool : List α) (reps : List β) (hit : β → α → Prop)
    (d : Nat) (pos : 0 < pool.length)
    (big : ∀ z ∈ reps, pool.length ≤ d * count pool (hit z))
    (limited : ∀ x ∈ pool, count reps (fun z => hit z x) ≤ d) :
    reps.length ≤ d*d := by
  let total (l : List β) (s : List α) := (l.map fun z => count s (hit z)).sum
  have lower (l : List β) (sub : l ⊆ reps) :
      l.length * pool.length ≤ d * total l pool := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have a := ih fun _ m => sub (.tail _ m)
      have b := big i (sub (.head _))
      unfold total at *
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.add_mul,
        Nat.one_mul,Nat.mul_add]
      omega
  have add (l : List β) (x : α) (s : List α) :
      total l (x::s) = count l (fun z => hit z x) + total l s := by
    induction l with
    | nil => simp [total,count]
    | cons i l ih =>
      unfold total count at *
      by_cases e : hit i x <;> simp [e] at * <;> omega
  have upper (s : List α) (sub : s ⊆ pool) : total reps s ≤ d * s.length := by
    induction s with
    | nil =>
      suffices ∀ l : List β, total l [] = 0 by simp [this]
      intro l
      induction l with
      | nil => rfl
      | cons i l ih => unfold total at *; simp [count] at *; exact ih
    | cons x s ih =>
      have a := ih fun _ m => sub (.tail _ m)
      have b := limited x (sub (.head _))
      rw [add,List.length_cons,Nat.mul_succ]
      omega
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc]
  exact Nat.le_trans (lower reps fun _ h => h)
    (Nat.mul_le_mul_left _ (upper pool fun _ h => h))

/-- If all heavy tests pass, every opposite claim is blocked. -/
theorem settle (pool : List α) (opposite : List β) (hit : β → α → Prop)
    (d : Nat) (pos : 0 < pool.length) (small : opposite.length ≤ d)
    (cross : ∀ x ∈ pool, ∃ i ∈ opposite, hit i x)
    (cheap : β → Prop)
    (passed : ∀ z ∈ opposite, pool.length ≤ d * count pool (hit z) → cheap z) :
    ¬ (∀ i ∈ opposite, ¬ cheap i) := by
  obtain ⟨i,m,t⟩ := heavy pool opposite hit cross pos
  exact fun h => h i m (passed i m (Nat.le_trans t (Nat.mul_le_mul_right _ small)))

theorem shrink (pool : List α) (hit : α → Prop) (d n : Nat)
    (major : n ≤ 2 * pool.length) (big : pool.length ≤ d * count pool hit)
    (next : Nat) (removed : next + count pool hit ≤ n) :
    2*d*next + n ≤ 2*d*n := by
  have a := Nat.mul_le_mul_left (2*d) removed
  rw [Nat.mul_add,Nat.mul_assoc 2 d (count pool hit)] at a
  omega

end
end LinearMatroid.ChainClaims

namespace LinearMatroid.ChainClaims

/-- Integer weights after rescaling by S at skips. The surviving true
record grows by S at every skipped nonblank. -/
theorem skip (blank other S : Nat) (rare : S*other ≤ blank+other) :
    blank + S*other ≤ 2*(blank+other) := by omega

theorem skips {b s t k : Nat} (ht : t ≤ s)
    (mass : (2^b)^(s-t) ≤ (2:Nat)^k * 2^s) :
    (b-1)*(s-t) ≤ k+t := by
  rw [← Nat.pow_mul,← Nat.pow_add] at mass
  have le : b*(s-t) ≤ k+s := by
    by_cases h : b*(s-t) ≤ k+s
    · exact h
    exact False.elim ((Nat.not_lt_of_ge mass)
      (Nat.pow_lt_pow_right (by decide) (by omega)))
  rw [Nat.sub_mul,Nat.one_mul]
  omega

end LinearMatroid.ChainClaims
