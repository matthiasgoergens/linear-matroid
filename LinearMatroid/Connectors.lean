import LinearMatroid.Cover

/-! Local pivot and tree charging for CONNECTORS.md. -/
namespace LinearMatroid.Connectors
variable {α : Type}

theorem flip (S : Mask α) (a b : α) : add a (add b S) = add b (add a S) := by
  funext i; simp [add, or_left_comm]

/-- Parallel after contracting S. Switching which element to contract
preserves the entire rank function on the remaining labels. -/
theorem parallel (M : Rank α) {S T : Mask α} {a b : α}
    (same : M.r (add a S) = M.r (add b S))
    (dep : M.r (add a (add b S)) ≤ M.r (add a S)) (sub : Sub S T) :
    M.r (add a T) = M.r (add b T) := by
  have h := M.diminish a (add b S) (add b T) (fun i h => h.imp_right (sub i))
  have k := M.diminish b (add a S) (add a T) (fun i h => h.imp_right (sub i))
  have u := M.step a (add b T)
  have v := M.step b (add a T)
  rw [flip S b a, flip T b a] at k
  rw [flip T b a] at v
  omega

def pair (M : Rank α) (S : Mask α) (x y : α) :=
  M.r (add x (add y S)) = M.r S + 2

theorem singles {M : Rank α} {S : Mask α} {x y : α} (h : pair M S x y) :
    M.r (add x S) = M.r S + 1 ∧ M.r (add y S) = M.r S + 1 := by
  unfold pair at h
  have := M.step x S
  have := M.step y S
  have := M.step x (add y S)
  have e := M.step y (add x S)
  rw [flip] at e
  omega

/-- Basis rows a,y, outsider columns b,x. Exchange a for b and
project both away. Outside the pivot rectangle entries are unchanged.
Inside the rectangle every zero becomes a one. -/
theorem pivot (M : Rank α) (S : Mask α) (a y b x : α)
    (basis : pair M S a y) (edge : pair M S b y) :
    (¬ (pair M S a b ∧ pair M S x y) →
      (pair M S b x ↔ pair M S a x)) ∧
    (pair M S a b → pair M S x y → ¬ pair M S a x → pair M S b x) := by
  obtain ⟨ha, hy⟩ := singles basis
  have hb := (singles edge).1
  have h := M.step x S
  have k := M.step x (add y S)
  have l := M.step a (add b S)
  have m := M.step a (add x S)
  constructor
  · intro outside
    by_cases ab : pair M S a b
    · have xy : ¬ pair M S x y := fun xy => outside ⟨ab,xy⟩
      by_cases live : M.r (add x S) = M.r S + 1
      · have p (z : α) := parallel M (a := x) (b := y) (T := add z S)
          (live.trans hy.symm) (by unfold pair at xy; omega) (fun _ h => Or.inr h)
        unfold pair at *
        rw [flip S b x, flip S a x, p b, p a, flip S y b, flip S y a]
        simp [edge,basis]
      · have n := M.step b (add x S)
        unfold pair
        omega
    · have p := parallel M (a := a) (b := b) (T := add x S)
        (ha.trans hb.symm) (by unfold pair at ab; omega) (fun _ h => Or.inr h)
      unfold pair
      rw [p]
  · intro ab xy ax
    have hx := (singles xy).1
    have p := parallel M (a := a) (b := x) (T := add b S)
      (ha.trans hx.symm) (by unfold pair at ax; omega) (fun _ h => Or.inr h)
    unfold pair
    rw [flip S b x, ← p]
    exact ab


/-- X,Y are the surviving neighbours of the two removed vertices.
Express connectivity by constancy of every edge-respecting colouring. -/
theorem connected (G H : α → α → Prop) (X Y : Mask α)
    (old : ∀ f : α → Bool, ∀ c, (∀ i j, G i j → f i = f j) →
      (∀ i, X i ∨ Y i → f i = c) → ∀ i, f i = c)
    (lost : ∀ i j, G i j → ¬ H i j → (X i ∧ Y j) ∨ (Y i ∧ X j))
    (fill : ∀ i j, X i → Y j → ¬ G i j → H i j)
    (u v : α) (xu : X u) (yv : Y v)
    (left : ∀ j, Y j → ¬ G u j) (right : ∀ i, X i → ¬ G i v)
    (f : α → Bool) (ok : ∀ i j, H i j → f i = f j) :
    ∀ i, f i = f u := by
  have same (i : α) (h : X i ∨ Y i) : f i = f u := by
    cases h with
    | inl x => exact (ok i v (fill i v x yv (right i x))).trans (ok u v (fill u v xu yv (left v yv))).symm
    | inr y => exact (ok u i (fill u i xu y (left i y))).symm
  apply old f _ _ same
  intro i j g
  by_cases h : H i j
  · exact ok i j h
  rcases lost i j g h with ⟨x,y⟩|⟨y,x⟩
  · exact (same i (.inl x)).trans (same j (.inr y)).symm
  · exact (same i (.inr y)).trans (same j (.inl x)).symm

private theorem count (l r : List α) (nd : l.Nodup) (sub : l ⊆ r) :
    l.length ≤ r.length := by
  classical
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    obtain ⟨na,n⟩ := List.nodup_cons.mp nd
    have m := sub (List.mem_cons_self (a := a) (l := l))
    have e := List.length_erase_of_mem m
    have q := ih (r.erase a) n (by
      intro b hb
      exact (List.mem_erase_of_ne (show b ≠ a by grind)).mpr (sub (by simp [hb])))
    have : 0 < r.length := List.length_pos_of_mem m
    simp only [List.length_cons]; omega

/-- Root at a terminal. Every connector has a child, and either its
parent or one of its children is a terminal. Thus it is the parent
or grandparent of a nonroot terminal. -/
theorem budget (C T : List α) (root : α) (p : α → α)
    (nd : C.Nodup) (disjoint : ∀ i, i ∈ C → i ≠ root ∧ i ∉ T)
    (child : ∀ i, i ∈ C → ∃ j, p j = i ∧ (j ∈ C ∨ j ∈ T))
    (touch : ∀ i, i ∈ C → p i = root ∨ p i ∈ T ∨ ∃ j ∈ T, p j = i) :
    C.length ≤ 2 * T.length := by
  have s : C ⊆ T.map p ++ T.map (fun i => p (p i)) := by
    intro i hi
    obtain ⟨j,eq,hj⟩ := child i hi
    rw [List.mem_append,List.mem_map,List.mem_map]
    rcases hj with cj|tj
    · obtain ⟨nr,nt⟩ := disjoint i hi
      rcases touch j cj with e|m|⟨k,m,h⟩
      · exact False.elim (nr (eq.symm.trans e))
      · exact False.elim (nt (eq ▸ m))
      · exact .inr ⟨k,m,by rw [h,eq]⟩
    · exact .inl ⟨j,tj,eq⟩
  have h := count _ _ nd s
  simp only [List.length_append,List.length_map] at h
  omega

end LinearMatroid.Connectors
