import LinearMatroid.SwapPivots

/-! A packet can play both roles. Split the pivots into two lists
before lifting to element swaps. -/
namespace LinearMatroid.PacketSwaps
open SwapPivots SwapComponents SwapLink ProjectedShore CellStars
variable {κ α : Type} {R : κ → κ → Prop}

def Good (R : κ → κ → Prop) (es l r : List (κ × κ)) :=
  l ⊆ es ∧ r ⊆ es ∧ l.Pairwise (fun e f => ¬weak R f.1 e.2) ∧
  r.Pairwise (fun e f => ¬weak R f.1 e.2) ∧
  (∀ x ∈ l, ∀ y ∈ r, x.1 ≠ y.1) ∧ l.length + r.length = es.length

theorem split (es : List (κ × κ)) (legal : ∀ e ∈ es, R e.1 e.2)
    (tri : es.Pairwise (fun e f => ¬R f.1 e.2)) :
    ∃ l r, Good R es l r := by
  induction es with
  | nil => exact ⟨[],[],by simp [Good]⟩
  | cons e es ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp tri
    obtain ⟨l,r,s,t,a,b,d,h⟩ := ih (fun f m => legal f (by simp [m])) tail
    have fresh (f) (m : f ∈ es) : e.1 ≠ f.1 := by
      intro q
      apply head f m
      rw [← q]
      exact legal e (by simp)
    by_cases k : ∃ f ∈ l, f.1 = e.2
    · obtain ⟨f,m,q⟩ := k
      refine ⟨l,e::r,fun x i => by simp [s i],List.cons_subset.mpr
        ⟨by simp,fun x i => by simp [t i]⟩,a,List.pairwise_cons.mpr ⟨?_,b⟩,?_,
        by simp only [List.length_cons]; omega⟩
      · intro y i z
        exact z.elim (fun p => d f m y i (q.trans p.symm)) (head y (t i))
      · intro x i y j
        rcases List.mem_cons.mp j with rfl|j
        · exact (fresh x (s i)).symm
        exact d x i y j
    refine ⟨e::l,r,List.cons_subset.mpr ⟨by simp,fun x i => by simp [s i]⟩,
      fun x i => by simp [t i],List.pairwise_cons.mpr ⟨?_,a⟩,b,?_,
      by simp only [List.length_cons]; omega⟩
    · intro y i z
      exact z.elim (fun p => k ⟨y,i,p⟩) (head y (s i))
    · intro x i y j
      rcases List.mem_cons.mp i with rfl|i
      · exact fresh y (t j)
      exact d x i y j

theorem bound {P Z : α → α → Prop} {M : Rank α}
    (c : Cell M P Z) (trans : ∀ x y z, P x y → P y z → P x z)
    (a : α → Nat) (ord : ∀ x y, Z x y → a x < a y)
    (A : Nat) (cap : ∀ k, Pack M P Z (fun _ => False) k → k ≤ A)
    (es : List (κ × κ)) (legal : ∀ e ∈ es, R e.1 e.2)
    (tri : es.Pairwise (fun e f => ¬R f.1 e.2))
    (lift : κ × κ → α × α)
    (miss : ∀ e ∈ es, Z (lift e).1 (lift e).2 ∧ ¬P (lift e).1 (lift e).2)
    (project : ∀ e ∈ es, ∀ f ∈ es, weak Z (lift f).1 (lift e).2 → weak R f.1 e.2) :
    es.length ≤ 2 * A := by
  have one (ts : List (κ × κ)) (s : ts ⊆ es)
      (t : ts.Pairwise (fun e f => ¬weak R f.1 e.2)) : ts.length ≤ A := by
    have h := cap _ (pack c trans a ord (ts.map lift) _ (fun _ _ _ h => h)
      (by
        intro x m
        obtain ⟨e,i,rfl⟩ := List.mem_map.mp m
        exact ⟨(miss e (s i)).1,(miss e (s i)).2,id⟩)
      (by
        rw [List.pairwise_map]
        exact t.imp_of_mem fun {e f} i j n d => n (project e (s i) f (s j) d)))
    rw [List.length_map] at h
    exact h
  obtain ⟨l,r,s,t,p,q,_,h⟩ := split es legal tri
  have := one l s p
  have := one r t q
  omega
end LinearMatroid.PacketSwaps
