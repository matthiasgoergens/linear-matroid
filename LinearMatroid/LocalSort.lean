import LinearMatroid.ChainClaims

/-! Sparse comparison requests for sorting parts of overlapping lists.
Weights for packing are represented by repetitions in a list. -/
namespace LinearMatroid.LocalSort
open Classical ChainClaims
noncomputable section
variable {V : Type}

theorem requests (adj : V → List V) (x : V) (small : List V)
    (num : small.length ≤ (adj x).length)
    (limit : ∀ y ∈ small, (adj y).length ≤ (adj x).length)
    (nbr : List V) (nd : nbr.Nodup)
    (via : ∀ z ∈ nbr, ∃ y ∈ small, z ∈ adj y) :
    nbr.length ≤ (adj x).length ^ 2 := by
  have ub (l : List V) (s : l ⊆ small) :
      (l.flatMap adj).length ≤ l.length * (adj x).length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have t := ih (fun _ h => s (.tail _ h))
      have u := limit a (s (.head _))
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have sub : nbr ⊆ small.flatMap adj := fun _ h => List.mem_flatMap.mpr (via _ h)
  rw [Nat.pow_two]
  exact Nat.le_trans (nd.length_le_of_subset sub)
    (Nat.le_trans (ub small (fun _ h => h)) (Nat.mul_le_mul_right _ num))

/-- List median for a sorted row, allowing repeated endpoints. -/
theorem middle (p : V → V → Prop) (refl : ∀ v, p v v)
    (xs : List V) (ord : xs.Pairwise p) (pos : 0 < xs.length) :
    ∃ y ∈ xs, xs.length ≤ 2 * count xs (fun v => p v y) ∧
      xs.length ≤ 2 * count xs (p y) := by
  let i := xs.length / 2
  have hi : i < xs.length := by unfold i; omega
  let y := xs[i]
  refine ⟨y,List.getElem_mem hi,?_,?_⟩
  · have all : ∀ v ∈ xs.take (i+1), p v y := by
      intro v h
      obtain ⟨j,m,rfl⟩ := List.getElem_of_mem h
      have b := m
      rw [List.length_take] at b
      rw [List.getElem_take]
      by_cases e : j = i
      · subst j; exact refl _
      exact List.pairwise_iff_getElem.mp ord j i (by omega) hi (by omega)
    have t : (xs.take (i+1)).length ≤ count xs (fun v => p v y) := by
      unfold count
      have a := (List.take_sublist (i+1) xs).filter (fun v => @decide (p v y) (propDecidable _))
      rw [List.filter_eq_self.mpr (fun v h => by simp [all v h])] at a
      exact a.length_le
    rw [List.length_take] at t
    unfold i at *
    omega
  · have all : ∀ v ∈ xs.drop i, p y v := by
      intro v h
      obtain ⟨j,m,rfl⟩ := List.getElem_of_mem h
      have b := m
      rw [List.length_drop] at b
      rw [List.getElem_drop]
      by_cases e : j = 0
      · subst j; simp [y,refl]
      exact List.pairwise_iff_getElem.mp ord i (i+j) hi (by omega) (by omega)
    have t : (xs.drop i).length ≤ count xs (p y) := by
      unfold count
      have a := (List.drop_sublist i xs).filter (fun v => @decide (p y v) (propDecidable _))
      rw [List.filter_eq_self.mpr (fun v h => by simp [all v h])] at a
      exact a.length_le
    rw [List.length_drop] at t
    unfold i at *
    omega

/-- Pack disjoint heavy chunks until every chunk intersects one chosen. -/
theorem pack {A : Type} (pool : List V) (keys : List A) (part : A → V → Prop)
    (k : Nat) (pos : 0 < pool.length)
    (large : ∀ i ∈ keys, pool.length ≤ k * count pool (part i)) :
    ∃ chosen : List A, chosen ⊆ keys ∧ chosen.length ≤ k ∧
      ∀ i ∈ keys, ∃ j ∈ chosen, ∃ y ∈ pool, part i y ∧ part j y := by
  let apart (l : List A) := l.Pairwise (fun i j => ∀ y ∈ pool, part i y → ¬ part j y)
  have cap (l : List A) (sub : l ⊆ keys) (dis : apart l) : l.length ≤ k := by
    have aux (s : List V) (ss : s ⊆ pool) :
        (l.map fun i => count s (part i)).sum ≤ s.length := by
      induction s with
      | nil =>
        suffices ∀ xs : List A, (xs.map fun i => count ([] : List V) (part i)).sum = 0 by simp [this]
        intro xs
        induction xs <;> simp [count] at *
        assumption
      | cons y s ih =>
        have lim (xs : List A) (d : apart xs) :
            (xs.map fun i => count (y::s) (part i)).sum ≤
            (xs.map fun i => count s (part i)).sum + 1 := by
          induction xs with
          | nil => simp
          | cons a xs step =>
            obtain ⟨off,tail⟩ := List.pairwise_cons.mp d
            specialize step tail
            simp only [List.map_cons,List.sum_cons]
            by_cases e : part a y
            · have eq : xs.map (fun i => count (y::s) (part i)) =
                  xs.map (fun i => count s (part i)) := by
                apply List.map_congr_left
                intro i m
                simp [count,off i m y (ss (.head _)) e]
              rw [eq]; simp [count,e]; omega
            · have eq : count (y::s) (part a) = count s (part a) := by simp [count,e]
              rw [eq]; omega
        exact Nat.le_trans (lim l dis) (Nat.add_le_add_right (ih fun _ m => ss (.tail _ m)) 1)
    have lower (s : List A) (ss : s ⊆ keys) :
        s.length * pool.length ≤ k * (s.map fun i => count pool (part i)).sum := by
      induction s with
      | nil => simp
      | cons i s ih =>
        have u := ih (fun _ m => ss (.tail _ m))
        have v := large i (ss (.head _))
        simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.add_mul,Nat.one_mul,Nat.mul_add]
        omega
    exact Nat.le_of_mul_le_mul_right
      (Nat.le_trans (lower l sub) (Nat.mul_le_mul_left _ (aux pool fun _ m => m))) pos
  suffices ∀ n : Nat, ∀ l : List A, l ⊆ keys → apart l → k ≤ l.length+n →
      ∃ c : List A, c ⊆ keys ∧ c.length ≤ k ∧
        ∀ i ∈ keys, ∃ j ∈ c, ∃ y ∈ pool, part i y ∧ part j y from
    this k [] (by simp) .nil (by simp)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l sub dis bound
    by_cases h : ∀ i ∈ keys, ∃ j ∈ l, ∃ y ∈ pool, part i y ∧ part j y
    · exact ⟨l,sub,cap l sub dis,h⟩
    obtain ⟨i,t⟩ := Classical.not_forall.mp h
    obtain ⟨mi,bad⟩ := Classical.not_imp.mp t
    have next : apart (i::l) := .cons
      (fun j m y r a b => bad ⟨j,m,y,r,a,b⟩) dis
    have inc : i::l ⊆ keys := List.cons_subset.mpr ⟨mi,sub⟩
    have b := cap _ inc next
    rw [List.length_cons] at b
    exact ih (n-1) (by omega) _ inc next (by simp only [List.length_cons]; omega)

end
end LinearMatroid.LocalSort

namespace LinearMatroid.LocalSort
open Classical ChainClaims
noncomputable section
variable {V A : Type}

/-- Each row has a representative. Overlapping rows have comparable
representatives. Keep a maximal antichain of maximal representatives,
breaking ties by row index via deletion. -/
theorem cover (keys : List A) (p : A → A → Prop)
    (refl : ∀ i, p i i) (tr : ∀ i j k, p i j → p j k → p i k)
    (row : A → V → Prop)
    (cmp : ∀ i j y, row i y → row j y → p i j ∨ p j i) :
    ∃ c : List A, c ⊆ keys ∧ (∀ i ∈ keys, ∃ j ∈ c, p i j) ∧
      c.Pairwise (fun i j => ∀ y, row i y → ¬row j y) := by
  induction keys with
  | nil => exact ⟨[],by simp⟩
  | cons x xs ih =>
    obtain ⟨c,sub,hit,dis⟩ := ih
    by_cases h : ∃ j ∈ c, p x j
    · refine ⟨c,fun _ m => .tail _ (sub m),?_,dis⟩
      intro i m
      rcases List.mem_cons.mp m with rfl|u
      · exact h
      exact hit i u
    let rest := c.filter fun j => decide (¬p j x)
    refine ⟨x::rest,?_,?_,?_⟩
    · intro i m
      rcases List.mem_cons.mp m with rfl|u
      · exact .head _
      exact .tail _ (sub (List.mem_filter.mp u).1)
    · intro i m
      rcases List.mem_cons.mp m with rfl|u
      · exact ⟨i,.head _,refl i⟩
      obtain ⟨j,r,t⟩ := hit i u
      by_cases e : p j x
      · exact ⟨x,.head _,tr i j x t e⟩
      exact ⟨j,.tail _ (List.mem_filter.mpr ⟨r,by simp [e]⟩),t⟩
    · refine .cons ?_ (dis.sublist List.filter_sublist)
      intro i m y a b
      obtain ⟨u,v⟩ := List.mem_filter.mp m
      exact (of_decide_eq_true v) ((cmp _ _ _ a b).resolve_left (fun e => h ⟨i,u,e⟩))

end
end LinearMatroid.LocalSort
