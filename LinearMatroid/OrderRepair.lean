import LinearMatroid.InversionMatch

/-! Simulating an order promise after covering the inverted comparisons. -/
namespace LinearMatroid.OrderRepair
open InversionMatch Classical
noncomputable section
variable {α : Type}

/-- Zero represents the sentinel. Positive values encode the actual
positions of the maxima of the surviving inclusive downsets. -/
structure Anchors (P : α → α → Prop) (p : Order α) (H : Mask α) where
  a : α → Nat
  upper : ∀ x z, ¬H z → z = x ∨ P z x → p.pos z + 1 ≤ a x
  attained : ∀ x, a x = 0 ∨ ∃ z, ¬H z ∧ (z = x ∨ P z x) ∧ a x = p.pos z + 1

variable {P : α → α → Prop} {p : Order α} {H : Mask α}
/-- In a transitive inversion relation, split at the upward closure of
the survivors. This gives an injection from a bipartite matching to H
even when the two copies of a label are both matched. -/
theorem matchingCharge (I : α → α → Prop) (trans : ∀ x y z, I x y → I y z → I x z)
    (cover : ∀ x y, I x y → ¬H x → H y) :
    ∃ g : α → α → α, (∀ x y, I x y → H (g x y)) ∧
      ∀ x y u v, I x y → I u v → g x y = g u v → x = u ∨ y = v := by
  let U := fun x => ∃ z, ¬H z ∧ (z = x ∨ I z x)
  have up {x y : α} (e : I x y) (a : U x) : U y ∧ H y := by
    obtain ⟨z,h,d⟩ := a
    have b := d.elim (fun eq => eq.symm ▸ e : z = x → I z y) (fun f => trans z x y f e)
    exact ⟨⟨z,h,.inr b⟩,cover z y b h⟩
  refine ⟨fun x y => if U x then y else x,?_,?_⟩
  · intro x y e
    dsimp only
    split
    · exact (up e ‹U x›).2
    · exact Classical.byContradiction fun h => ‹¬U x› ⟨x,h,.inl rfl⟩
  · intro x y u v a b eq
    dsimp only at eq
    split at eq <;> split at eq
    · exact .inr eq
    · exact False.elim (‹¬U u› (eq ▸ (up a ‹U x›).1))
    · exact False.elim (‹¬U x› (eq.symm ▸ (up b ‹U u›).1))
    · exact .inl eq


theorem fixed (A : Anchors P p H)
    (safe : ∀ x y, P x y → ¬H x → ¬H y → p.pos x < p.pos y)
    {x : α} (hx : ¬H x) : A.a x = p.pos x + 1 := by
  have := A.upper x x hx (.inl rfl)
  rcases A.attained x with h | ⟨z,hz,rfl|e,h⟩
  · omega
  · exact h
  · have := safe z x e hz hx
    omega

def code (A : Anchors P p H) (t : Order α) (x : α) := A.a x * t.size + t.pos x

theorem block (A : Anchors P p H) (t : Order α) {x y : α}
    (h : A.a x < A.a y) : code A t x < code A t y := by
  have u := Nat.mul_le_mul_right t.size (show A.a x + 1 ≤ A.a y from h)
  rw [Nat.succ_mul] at u
  have := t.bound x
  unfold code
  omega

def virtual (A : Anchors P p H) (t : Order α) : Order α where
  pos := code A t
  inj := by
    intro x y e
    have a : A.a x = A.a y := by
      have l : ¬ A.a x < A.a y := fun h => Nat.ne_of_lt (block A t h) e
      have r : ¬ A.a y < A.a x := fun h => Nat.ne_of_lt (block A t h) e.symm
      omega
    unfold code at e
    rw [a] at e
    exact t.inj (Nat.add_left_cancel e)
  size := (p.size + 1) * t.size
  bound := by
    intro x
    have h : A.a x ≤ p.size := by
      rcases A.attained x with e | ⟨z,_,_,e⟩
      · omega
      · have := p.bound z
        omega
    have := Nat.mul_le_mul_right t.size h
    have := t.bound x
    unfold code
    rw [Nat.succ_mul]
    omega

theorem respects (A : Anchors P p H) (t : Order α)
    (trans : ∀ x y z, P x y → P y z → P x z)
    (topo : ∀ x y, P x y → t.pos x < t.pos y)
    (x y : α) (e : P x y) : (virtual A t).pos x < (virtual A t).pos y := by
  have le : A.a x ≤ A.a y := by
    rcases A.attained x with h | ⟨z,hz,d,h⟩
    · omega
    rw [h]
    apply A.upper y z hz
    exact .inr (d.elim (fun eq => eq.symm ▸ e) (fun f => trans z x y f e))
  rcases Nat.eq_or_lt_of_le le with h|h
  · change code A t x < code A t y
    unfold code
    rw [h]
    exact Nat.add_lt_add_left (topo x y e) _
  · exact block A t h

def labels (xs : List α) (D : Mask α) := xs.filter fun x => decide (D x)

theorem distance (M : Rank α) (A : Anchors P p H) (t : Order α)
    (safe : ∀ x y, P x y → ¬H x → ¬H y → p.pos x < p.pos y)
    (xs : List α) (nd : xs.Nodup) (full : ∀ x, x ∈ xs) :
    (labels xs (fun x => win M p x ∧ ¬win M (virtual A t) x)).length ≤
      (labels xs H).length := by
  let q := virtual A t
  let D := fun x => win M p x ∧ ¬win M q x
  let L := labels xs D
  have ok (x : α) (m : x ∈ L) : D x := by simpa [L,labels] using (List.mem_filter.mp m).2
  have ex (x : α) : ∃ y, D x → paired M p q x y := by
    by_cases d : D x
    · obtain ⟨y,a,_⟩ := matching d.1 d.2
      exact ⟨y,fun _ => a⟩
    exact ⟨x,fun h => absurd h d⟩
  let f := fun x => choose (ex x)
  have pair (x : α) (m : x ∈ L) : paired M p q x (f x) := choose_spec (ex x) (ok x m)
  let g := fun x => if H x then x else f x
  have sub : L.map g ⊆ labels xs H := by
    intro y m
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    apply List.mem_filter.mpr
    refine ⟨full _,decide_eq_true ?_⟩
    unfold g
    split
    · assumption
    rename_i hx
    apply Classical.byContradiction
    intro hy
    obtain ⟨u,v⟩ := inversion (pair x mx)
    have w : A.a x < A.a (f x) := by rw [fixed A safe hx,fixed A safe hy]; omega
    exact (Nat.lt_asymm (block A t w) v)
  have nod : (L.map g).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ (show L.Nodup from List.Pairwise.filter _ nd)
    intro x y mx my ne eq
    have a := pair x mx
    have b := pair y my
    unfold g at eq
    split at eq <;> split at eq
    · exact ne eq
    · exact b.2.1.2 (eq ▸ a.1.1)
    · exact a.2.1.2 (eq.symm ▸ b.1.1)
    · have k := reversePair a
      rw [eq] at k
      exact ne (endpoint k.2.2 (reversePair b).2.2 a.1.2 b.1.2)
  simpa only [List.length_map] using nod.length_le_of_subset sub

theorem budget (n h : Nat) (small : 96 * 1025 * h ≤ n) :
    48 * 1024 * 19 * 1025 * h + 37 * 1024 * n + 48 * 22 * n ≤ 48 * 1014 * n := by
  omega

end
end LinearMatroid.OrderRepair
