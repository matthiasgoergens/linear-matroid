import LinearMatroid.SampleCut
import LinearMatroid.Freeze

/-! Keep a prediction B throughout a sampled restriction. Its error counts
greedy winners outside B. All lists run from expensive to cheap. -/
namespace LinearMatroid.Repair
open Classical SampleCut Freeze
noncomputable section
variable {α : Type}

def errors (M : Rank α) (B A : Mask α) (xs : List α) :=
  tally (fun x t => ¬ B x ∧ takeItem M A x t) xs

private theorem split_count (M : Rank α) (B A : Mask α) (xs : List α) :
    errors M B A xs + tally (fun x t => B x ∧ takeItem M A x t) xs = M.r (seen A xs) := by
  rw [← greedy_rank]
  unfold errors
  induction xs with
  | nil => rfl
  | cons x t ih =>
    simp only [tally]
    by_cases h : B x <;> simp [h] <;> omega

/-- No independence assumption on B. Restricting while retaining the
prediction cannot increase the number of unexpected winners. -/
theorem inherit_error (M : Rank α) (B A D : Mask α) (ba : Sub B A) (ad : Sub A D)
    (xs : List α) (full : ∀ x, x ∈ xs) : errors M B A xs ≤ errors M B D xs := by
  have h : tally (fun x t => B x ∧ takeItem M D x t) xs ≤
      tally (fun x t => B x ∧ takeItem M A x t) xs := by
    clear full
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      simp only [tally]
      split
      next e => rw [ite_eq_left ⟨e.1, restrict_take ad (ba x e.1) e.2⟩]; omega
      next => omega
  have mono := dr M xs full (A := seen A xs)
    (B := seen D xs) (fun y hy => ⟨hy.1, ad y hy.2⟩) (seen D xs)
  have eq (U : Mask α) (u : Sub U (seen D xs)) : join U (seen D xs) = seen D xs := by
    funext x; exact propext ⟨fun e => e.elim (u x) id, Or.inr⟩
  rw [eq _ (fun _ e => e), eq _ (fun y hy => ⟨hy.1, ad y hy.2⟩)] at mono
  have := split_count M B A xs
  have := split_count M B D xs
  omega

def keep (M : Rank α) (B S : Mask α) (x : α) (t : List α) :=
  ¬ B x ∧ weak M (join B S) x t

theorem safe (M : Rank α) (B S : Mask α) (x : α) (t : List α)
    (h : takeItem M allItems x t) : B x ∨ keep M B S x t := by
  by_cases b : B x
  · exact .inl b
  exact .inr ⟨b, (SampleCut.safe M (join B S) x t).2 h⟩

theorem fair (M : Rank α) (B S : Mask α) (x : α) (t : List α) (fresh : x ∉ t) :
    keep M B (add x S) x t = keep M B S x t := by
  have e : seen (join B (add x S)) t = seen (join B S) t := by
    funext y; by_cases h : y = x <;> simp [seen,join,add,h,fresh]
  simp only [keep,weak,e]

theorem sampled_count (M : Rank α) (B S : Mask α) (xs : List α) :
    tally (fun x t => S x ∧ keep M B S x t) xs = errors M B (join B S) xs := by
  unfold errors
  congr 1
  funext x t
  simp only [keep,weak,takeItem,join]
  by_cases b : B x <;> simp [b]

/-- Each label is included on one of c+1 equiprobable outcomes. -/
def massD (c : Nat) : List α → (Mask α → Nat) → Nat
  | [], f => f (fun _ => False)
  | x::xs, f => c * massD c xs f + massD c xs (fun s => f (add x s))

theorem plus (c : Nat) (xs : List α) (f g : Mask α → Nat) :
    massD c xs (fun s => f s + g s) = massD c xs f + massD c xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x t ih =>
    simp only [massD,ih,Nat.mul_add]
    omega

theorem mono (c : Nat) (xs : List α) (f g : Mask α → Nat) (h : ∀ s, f s ≤ g s) :
    massD c xs f ≤ massD c xs g := by
  induction xs generalizing f g with
  | nil => exact h _
  | cons x t ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left c (ih f g h))
      (ih (fun s => f (add x s)) (fun s => g (add x s)) (fun _ => h _))

theorem absent (c : Nat) (xs : List α) (x : α) (hx : x ∉ xs) (f : Mask α → Nat) :
    massD c xs (fun s => if s x then f s else 0) = 0 := by
  induction xs generalizing f with
  | nil => simp [massD]
  | cons y t ih =>
    simp only [List.mem_cons,not_or] at hx
    simp only [massD,ih hx.2,add,hx.1,false_or,Nat.mul_zero,Nat.zero_add]

theorem coin (c : Nat) (xs : List α) (nd : xs.Nodup) (x : α) (hx : x ∈ xs)
    (f : Mask α → Nat) (free : ∀ s, f (add x s) = f s) :
    massD c xs f = (c+1) * massD c xs (fun s => if s x then f s else 0) := by
  induction xs generalizing f with
  | nil => simp at hx
  | cons y t ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    by_cases e : x = y
    · subst y
      have u (s : Mask α) : add x s x := .inl rfl
      simp only [massD,absent c t x a,free,u,ite_true,Nat.mul_zero,Nat.zero_add,Nat.add_mul,Nat.one_mul]
    · have z := ih b (List.mem_cons.mp hx |>.resolve_left e)
      have h := z (fun s => f (add y s)) (fun s => by
        rw [show add y (add x s) = add x (add y s) by funext j; simp [add,or_left_comm],free])
      have u (s : Mask α) : add y s x = s x := by simp [add,e]
      rw [massD,massD,z f free,h]
      simp only [u,Nat.mul_add,Nat.mul_left_comm c (c+1)]

theorem bound (M : Rank α) (B : Mask α) (xs : List α) (full : ∀ x, x ∈ xs)
    (nd : xs.Nodup) (c : Nat) :
    massD c xs (fun s => tally (keep M B s) xs) ≤
      (c+1) * massD c xs (fun _ => errors M B allItems xs) := by
  have eq (ys : List α) (hn : ys.Nodup) :
      massD c xs (fun s => tally (keep M B s) ys) =
        (c+1) * massD c xs (fun s => tally (fun x t => s x ∧ keep M B s x t) ys) := by
    induction ys with
    | nil =>
      have h := plus c xs (fun _ => 0) (fun _ => 0)
      simp only [Nat.add_zero] at h
      have z : massD c xs (fun _ => 0) = 0 := by omega
      simp [tally,z]
    | cons x t ih =>
      obtain ⟨a,b⟩ := List.nodup_cons.mp hn
      let f := fun s => if keep M B s x t then 1 else 0
      have e := coin c xs nd x (full x) f (fun s => by simp only [f,fair M B s x t a])
      have u : (fun s => if s x then f s else 0) =
          (fun s => @ite Nat (s x ∧ keep M B s x t) (propDecidable _) 1 0) := by
        funext s; by_cases v : s x <;> simp [v,f]
      rw [u] at e
      simp only [tally,plus,ih b,Nat.mul_add (c+1)]
      exact congrArg (· + _) e
  rw [eq xs nd]
  apply Nat.mul_le_mul_left
  apply mono
  intro s
  rw [sampled_count]
  exact inherit_error M B _ _ (fun _ h => .inl h) (fun _ _ => trivial) xs full

end
end LinearMatroid.Repair

namespace LinearMatroid.Repair
/-- One two-sided level. D is the child scale, D² the parent scale.
m is total expected child size, q the expected charge, after clearing
any common denominator (also scale n and k). L bounds sorting per label. -/
theorem charge (D L n m k q a : Nat) (pos : 0 < D) (small : D ≤ L)
    (children : 2*D*m ≤ n + 32*D*D*k)
    (cost : D*q ≤ D*n + (2*D+L)*m + D*4*a*L*k) :
    D*D*q ≤ (2*D*D+L)*n + D*D*(4*a+48)*L*k := by
  have h := Nat.mul_le_mul_left (2*D+L) children
  have u := Nat.mul_le_mul_left (2*D) cost
  have v := Nat.mul_le_mul_right n (show 2*D ≤ 2*D*D from Nat.le_mul_of_pos_right _ pos)
  have w := Nat.mul_le_mul_right (64*D*D*k) small
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at h u v w ⊢
  simp only [← Nat.mul_assoc] at h u v w ⊢
  omega
end LinearMatroid.Repair

namespace LinearMatroid.Repair
open Classical Freeze
noncomputable section
variable {α : Type}

theorem false_positives (M : Rank α) (B A D : Mask α) (ba : Sub B A) (ad : Sub A D)
    (xs : List α) :
    tally (fun x t => B x ∧ ¬ takeItem M A x t) xs ≤
      tally (fun x t => B x ∧ ¬ takeItem M D x t) xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    simp only [tally]
    split
    next e =>
      have h : ¬ takeItem M D x t := fun u => e.2 (restrict_take ad (ba x e.1) u)
      rw [ite_eq_left ⟨e.1,h⟩]
      omega
    next => omega

/-- Solving the second restriction gives the original answer, position by
position. K need only contain every outsider passing the filter. -/
theorem finish (M : Rank α) (B S K : Mask α) (xs : List α) (full : ∀ x, x ∈ xs)
    (out : ∀ x t, (∃ a, xs = a ++ x::t) → keep M B S x t → K x)
    (x : α) (t : List α) (atx : ∃ a, xs = a ++ x::t) :
    takeItem M allItems x t ↔ takeItem M (join B K) x t := by
  have h := LocalOrder.residual M xs full (fun _ => False) (join B K)
    (fun y u e => ⟨False.elim, fun p => Or.imp_right (out y u e) (safe M B S y u p)⟩)
    x t atx id
  have eq (A : Mask α) : LocalOrder.pool (fun _ => False) A t = seen A t := by
    funext y; simp [LocalOrder.pool]
  simpa [LocalOrder.pick,eq,takeItem] using h
end
end LinearMatroid.Repair

namespace LinearMatroid.Repair
/-- Expected sizes, scaled by any common denominator. The first filter
retains B plus u outsiders. Its sampled solve uses a dual sample of size
t and a filtered dual problem of size v. The prediction has rank-many
labels but need not be independent. -/
theorem bootstrap (n b k s t u v : Nat) (orient : 2*b ≤ n)
    (accuracy : 96*k ≤ n) (sample : 16*s + b ≤ n)
    (dualSample : 3*t ≤ b+s) (outside : u ≤ 16*k)
    (dualKeep : v ≤ 3*(s+k)) :
    32*(t + v + (b+u)) ≤ 31*n := by
  omega

def shrink (n : Nat) : List Nat → Prop
  | [] => True
  | m::ms => 32*m ≤ 31*n ∧ shrink m ms

/-- A bound for arbitrary finite truncations of the recursion tree.
The frontier already includes the root in the first step. -/
theorem geometric (levels : List Nat) (n : Nat)
    (step : shrink n levels) :
    n + levels.sum ≤ 32*n := by
  induction levels generalizing n with
  | nil => simp; omega
  | cons m ms ih =>
    rw [shrink] at step
    have := ih m step.2
    have := step.1
    rw [List.sum_cons]
    omega
end LinearMatroid.Repair
