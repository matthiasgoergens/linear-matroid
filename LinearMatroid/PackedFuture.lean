import LinearMatroid.FutureTrees
import LinearMatroid.LocalCut

/-! Interleaving diameter and prediction accounting for packing levels. -/
namespace LinearMatroid.PackedFuture
open Classical LocalOrder LocalCut
noncomputable section
variable {α : Type}

/-- Every label sees the same cheaper members of its own block. -/
def agree (blocks : List (Mask α)) (xs ys : List α) :=
  ∀ A ∈ blocks, ∀ x, A x → ∀ t u, (∃ a, xs = a ++ x::t) →
    (∃ b, ys = b ++ x::u) → seen A t = seen A u

def covers (M : Rank α) (R T : List (Mask α)) (P : Mask α) (xs : List α) :=
  ∀ x t, (∃ a, xs = a ++ x::t) →
    candidates M (side T) R x t ∨ candidates M (side R) T x t → P x

theorem transfer (M : Rank α) (R T : List (Mask α)) (P : Mask α)
    (xs ys : List α) (full : ∀ x, x ∈ xs)
    (same : agree (R ++ T) xs ys) (h : covers M R T P xs) :
    covers M R T P ys := by
  intro x u hy q
  obtain ⟨a,t,e⟩ := List.append_of_mem (full x)
  have hx : ∃ b, xs = b ++ x::t := ⟨a,e⟩
  have move (B A : Mask α) (m : A ∈ R ++ T) (p : pick M B A x u) :
      pick M B A x t := by
    have eq : pool B A t = pool B A u := by
      unfold pool
      rw [same A m x p.1 t u hx hy]
    exact ⟨p.1,by rw [eq]; exact p.2⟩
  apply h x t hx
  rcases q with (⟨A,m,p⟩ | ⟨A,m,p⟩)
  · exact .inl ⟨A,m,move _ _ (by simp [m]) p⟩
  · exact .inr ⟨A,m,move _ _ (by simp [m]) p⟩

theorem perm (P : Mask α) {xs ys : List α} (p : xs.Perm ys) :
    sizeOfMask P xs = sizeOfMask P ys := by
  unfold sizeOfMask
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [tally,ih]
  | swap => simp only [tally]; omega
  | trans _ _ i j => exact i.trans j

private theorem count (M : Rank α) (Z D : Mask α) (zs : List α)
    (g : ∀ x t, (∃ a, zs = a ++ x::t) → (Z x ↔ takeItem M allItems x t)) :
    sizeOfMask (fun x => Z x ∧ D x) zs =
    tally (fun x t => takeItem M allItems x t ∧ D x) zs := by
  unfold sizeOfMask
  induction zs with
  | nil => rfl
  | cons x l ih =>
    have e := ih (by
      intro y t h
      obtain ⟨a,ha⟩ := h
      exact g y t ⟨x::a,by simp [ha]⟩)
    simp only [tally,g x l ⟨[],rfl⟩,e]
    split <;> rfl

/-- P fits the rank in the chosen polarity. G and H are greedy
answers to two orders agreeing inside all blocks. -/
theorem diameter (M : Rank α) (R T : List (Mask α)) (P G H : Mask α)
    (xs ys : List α) (p : xs.Perm ys) (full : ∀ x, x ∈ xs)
    (part : ∀ x, side R x ↔ ¬ side T x)
    (same : agree (R ++ T) xs ys) (cv : covers M R T P xs)
    (fits : sizeOfMask P xs ≤ M.r allItems)
    (gx : ∀ x t, (∃ a, xs = a ++ x::t) → (G x ↔ takeItem M allItems x t))
    (hy : ∀ x t, (∃ a, ys = a ++ x::t) → (H x ↔ takeItem M allItems x t)) :
    sizeOfMask (fun x => G x ∧ ¬ H x) xs + 2*M.r allItems ≤
      2*(M.r (side R) + M.r (side T)) := by
  have fy : ∀ x, x ∈ ys := fun x => p.mem_iff.mp (full x)
  have a := LocalCut.misses M xs full R T part P cv
  have b := LocalCut.misses M ys fy R T part P (transfer M R T P xs ys full same cv)
  rw [← count M G (fun x => ¬P x) xs gx] at a
  rw [← count M H (fun x => ¬P x) ys hy, ← perm _ p] at b
  have rank := greedy_rank M allItems ys
  rw [show seen allItems ys = allItems by funext x; simp [seen,fy]] at rank
  have h := count M H (fun _ => True) ys hy
  simp only [and_true] at h
  have eq : sizeOfMask H xs = M.r allItems := (perm H p).trans (h.trans rank)
  have tri (l : List α) :
      sizeOfMask (fun x => G x ∧ ¬ H x) l + sizeOfMask H l ≤
      sizeOfMask (fun x => G x ∧ ¬ P x) l +
      sizeOfMask (fun x => H x ∧ ¬ P x) l + sizeOfMask P l := by
    unfold sizeOfMask
    induction l with
    | nil => simp [tally]
    | cons x l ih => simp only [tally]; grind
  have := tri xs
  omega

theorem accuracy (n c p x f r t j : Nat) (hc : 1 ≤ c)
    (run : FutureTrees.Run (65536*c) p x f r t)
    (root : p ≤ 32*c*n) (small : 256*t ≤ n)
    (patch : j ≤ 2*f)
    (reward : 131072*c*r ≤ 64*c*n + x + c*j) :
    96*f ≤ n := by
  have h := FutureTrees.telescope run
  have h1 := Nat.mul_le_mul_left c patch
  have h2 := Nat.mul_le_mul_left c small
  apply Nat.le_of_mul_le_mul_left _ hc
  grind

end
end LinearMatroid.PackedFuture

namespace LinearMatroid.PackedFuture
variable {α : Type}

/-- Assign each final forest edge to its endpoint farther from a
root. Distinct endpoints pay for both depth occurrences. -/
theorem depthBill {β : Type} (edges : List β) (vertices : List α)
    (owner : β → α) (depth : β → Nat) (visits : α → Nat)
    (unique : (edges.map owner).Nodup)
    (inside : edges.map owner ⊆ vertices)
    (active : ∀ e ∈ edges, depth e ≤ visits (owner e)) :
    2 * (edges.map depth).sum ≤ 2 * (vertices.map visits).sum := by
  have a : (edges.map depth).sum ≤ ((edges.map owner).map visits).sum := by
    clear unique inside
    induction edges with
    | nil => simp
    | cons e es ih =>
      have h := active e (by simp)
      have t := ih (fun x hx => active x (by simp [hx]))
      simp only [List.map_cons,List.sum_cons]
      omega
  have b (xs ys : List α) (nd : xs.Nodup) (sub : xs ⊆ ys) :
      (xs.map visits).sum ≤ (ys.map visits).sum := by
    induction xs generalizing ys with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨l,r,eq⟩ := List.append_of_mem (sub List.mem_cons_self)
      subst ys
      rw [List.nodup_cons] at nd
      have t := ih (l++r) nd.2 (by
        intro y hy
        have := sub (List.mem_cons_of_mem x hy)
        simp only [List.mem_append,List.mem_cons] at *
        grind)
      simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append] at t ⊢
      omega
  have := b _ _ unique inside
  omega

end LinearMatroid.PackedFuture
