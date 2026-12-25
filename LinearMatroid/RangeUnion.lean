import LinearMatroid.ChainRange

/-! Sorting by blocks bounds the range of a union of two cuts. -/
namespace LinearMatroid.RangeUnion
open ChainRange Classical
noncomputable section
variable {α : Type} {p t u v : α → α → Prop} {M : Rank α} {xs : List α}
abbrev Rel (α : Type) := α → α → Prop
def union (A B : Mask α) : Mask α := fun x => A x ∨ B x
def span (M : Rank α) (p : Rel α) (xs : List α) (A : Mask α) (r : Nat) :=
  ∀ u v, Ext p u → Ext p v → count M u A xs ≤ count M v A xs + r

/-- Groups below i have been placed at the front, in fixed tie order t.
The rest keep the input order u. -/
def stage (g : α → Nat) (t u : Rel α) (i : Nat) (x y : α) :=
  (g x < i ∧ (g x < g y ∨ (g x = g y ∧ t x y))) ∨
  (i ≤ g x ∧ i ≤ g y ∧ u x y)

theorem legal (g : α → Nat) (mono : ∀ x y, p x y → g x ≤ g y)
    (et : Ext p t) (eu : Ext p u) (i : Nat) : Ext p (stage g t u i) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro x
    have := et.irr x
    have := eu.irr x
    unfold stage; grind
  · intro x y z
    have a : t x y → t y z → t x z := fun h k => et.tr h k
    have b : u x y → u y z → u x z := fun h k => eu.tr h k
    unfold stage; grind
  · intro x y ne
    have := et.tot x y ne
    have := eu.tot x y ne
    unfold stage; grind
  · intro x y h
    have := mono x y h
    have := et.keep h
    have := eu.keep h
    unfold stage; grind

theorem loss (M : Rank α) (g : α → Nat) (t u : Rel α) (i : Nat) (x : α)
    (ne : g x ≠ i) : win M (stage g t u (i+1)) x → win M (stage g t u i) x := by
  intro h
  refine Rank.smaller ?_ h
  intro y hy
  unfold stage at *
  grind

def only (M : Rank α) (u v : Rel α) (A : Mask α) :=
  ∀ x, ¬A x → win M v x → win M u x

private theorem gain (A B : Mask α) (sub : Sub A B) (h : only M u v A)
    (xs : List α) :
    count M v B xs + count M u A xs ≤ count M u B xs + count M v A xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    have := sub x
    have := h x
    simp only [count,sizeOfMask,tally] at ih ⊢
    grind

private theorem down (A B : Mask α) (h : only M u v (fun x => ¬union A B x))
    (xs : List α) :
    count M u (union A B) xs + count M v A xs + count M v B xs ≤
      count M v (union A B) xs + count M u A xs + count M u B xs ∧
    count M v (union A B) xs ≤ count M u (union A B) xs := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons x l ih =>
    have w := h x
    simp only [count,sizeOfMask,tally,union] at ih w ⊢
    grind

def uniform (M : Rank α) (p : Rel α) (xs : List α) :=
  ∀ u v, Ext p u → Ext p v → count M u allItems xs = count M v allItems xs

theorem bound (A B : Mask α) (g : α → Nat)
    (mono : ∀ x y, p x y → g x ≤ g y)
    (kind : ∀ j x, (g x = 3*j → A x) ∧ (g x = 3*j+1 → B x) ∧
      (g x = 3*j+2 → ¬union A B x))
    (size : uniform M p xs) {a b : Nat} (ra : span M p xs A a) (rb : span M p xs B b)
    (h : Nat) (small : ∀ x, g x < 3*h) :
    span M p xs (union A B) (h*(a+b) + h*(a+b)) := by
  intro t u et eu
  let T := union A B
  have route (v : Rel α) (ev : Ext p v) (j : Nat) :
      count M (stage g t v (3*j)) T xs ≤ count M v T xs + j*(a+b) ∧
      count M v T xs ≤ count M (stage g t v (3*j)) T xs + j*(a+b) := by
    induction j with
    | zero =>
      rw [show stage g t v (3*0) = v by funext x y; simp [stage]]
      simp
    | succ j ih =>
      let s := stage g t v
      have ok : ∀ i, Ext p (s i) := legal g mono et ev
      let i := 3*j
      have ax : only M (s i) (s (i+1)) A :=
        fun x n => loss M g t v i x (fun e => n ((kind j x).1 e))
      have bx : only M (s (i+1)) (s (i+2)) B :=
        fun x n => loss M g t v (i+1) x (fun e => n ((kind j x).2.1 e))
      have cx : only M (s (i+2)) (s (i+3)) (fun x => ¬T x) :=
        fun x n => loss M g t v (i+2) x (fun e => n ((kind j x).2.2 e))
      have up {y z : Rel α} (ey : Ext p y) (ez : Ext p z) (w : only M y z T) :
          count M y T xs ≤ count M z T xs := by
        have := gain T allItems (fun _ _ => trivial) w xs
        have := size y z ey ez
        omega
      have aa := up (ok i) (ok (i+1)) (fun x n => ax x (fun f => n (.inl f)))
      have bb := up (ok (i+1)) (ok (i+2)) (fun x n => bx x (fun f => n (.inr f)))
      have ag := gain A T (fun _ => Or.inl) ax xs
      have bg := gain B T (fun _ => Or.inr) bx xs
      have d := down A B cx xs
      have := ra _ _ (ok (i+1)) (ok i)
      have := rb _ _ (ok (i+2)) (ok (i+1))
      have := ra _ _ (ok (i+2)) (ok (i+3))
      have := rb _ _ (ok (i+2)) (ok (i+3))
      rw [Nat.succ_mul j (a+b),show 3*(j+1) = i+3 by unfold i; omega]
      change count M (s i) T xs ≤ _ ∧ _ ≤ count M (s i) T xs + _ at ih
      change count M (s (i+3)) T xs ≤ _ ∧ _ ≤ count M (s (i+3)) T xs + _
      unfold T at *
      omega
  have eq : stage g t u (3*h) = stage g t t (3*h) := by
    funext x y; simp [stage,small x,Nat.not_le.mpr (small x)]
  have l := (route t et h).2
  have r := (route u eu h).1
  rw [eq] at r
  unfold T at l r
  omega

theorem total (M : Rank α) (e : Ext p u) (nd : xs.Nodup) (full : ∀ x, x ∈ xs) :
    count M u allItems xs = M.r allItems := by
  let le := fun x y => decide (¬u x y)
  let ys := xs.mergeSort le
  have perm : ys.Perm xs := List.mergeSort_perm _ _
  have eq {l r : List α} (hp : l.Perm r) : count M u allItems l = count M u allItems r := by
    induction hp with
    | nil => rfl
    | cons _ _ ih => simp only [count,sizeOfMask,tally] at ih ⊢; omega
    | swap => simp only [count,sizeOfMask,tally]; omega
    | trans _ _ h k => exact h.trans k
  have sorted : ys.Pairwise (fun x y => ¬u x y) := by
    have tr {a b c} (ab : ¬u a b) (bc : ¬u b c) : ¬u a c := by
      intro ac
      by_cases h : a = b
      · exact bc (h ▸ ac)
      exact bc (e.tr ((e.tot a b h).resolve_left ab) ac)
    have sym (a b) : ¬u a b ∨ ¬u b a :=
      or_iff_not_imp_left.mpr (fun h k => e.irr a (e.tr (Classical.byContradiction h) k))
    simpa [le,ys] using List.pairwise_mergeSort (le := le)
      (by intros; simp [le] at *; exact tr (by assumption) (by assumption))
      (by intro a b; simpa [le] using sym a b) xs
  have fy : ∀ x, x ∈ ys := fun x => perm.mem_iff.mpr (full x)
  have aux (l : List α) (d : l.Nodup) (s : l.Pairwise (fun x y => ¬u x y))
      (ideal : ∀ x, x ∈ l → ∀ y, u y x → y ∈ l) :
      count M u allItems l = tally (takeItem M allItems) l := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      obtain ⟨no,tail⟩ := List.nodup_cons.mp d
      obtain ⟨hd,rest⟩ := List.pairwise_cons.mp s
      have mem (z) (m : z ∈ x::l) (y) (h : u y z) : y ∈ l := by
        refine (List.mem_cons.mp (ideal z m y h)).resolve_left ?_
        rintro rfl
        rcases List.mem_cons.mp m with rfl|a
        · exact e.irr _ h
        · exact hd z a h
      specialize ih tail rest (fun z m => mem z (by simp [m]))
      have same : (fun y => u y x) = seen allItems l := by
        funext y
        exact propext ⟨fun h => ⟨mem x (by simp) y h,trivial⟩,fun h =>
          (e.tot y x (by rintro rfl; exact no h.1)).resolve_right (hd y h.1)⟩
      have w : win M u x ↔ takeItem M allItems x l := by
        unfold win takeItem; rw [same]; simp [allItems]
      simp only [count,sizeOfMask,tally,w] at *
      unfold allItems at *
      simp_all
  rw [← eq perm,aux ys (perm.nodup_iff.mpr nd) sorted (fun _ _ y _ => fy y),greedy_rank]
  rw [show seen allItems ys = allItems by funext y; simp [seen,fy]]

theorem height (A B : Mask α) (nd : xs.Nodup) (full : ∀ x, x ∈ xs)
    {a b : Nat} (ra : span M p xs A a) (rb : span M p xs B b)
    (h : Nat) (level : α → Nat) (small : ∀ x, level x < h)
    (lt : ∀ x y, p x y → level x < level y) :
    span M p xs (union A B) (h*(a+b) + h*(a+b)) := by
  let g := fun x => 3 * level x + if A x then 0 else if B x then 1 else 2
  apply bound A B g _ _ _ ra rb h
  · intro x; have := small x; unfold g; split <;> try split <;> omega
    omega
  · intro x y hy; have := lt x y hy; unfold g; grind
  · intro j x; unfold g union; grind
  · exact fun u v i j => (total M i nd full).trans (total M j nd full).symm
end
end LinearMatroid.RangeUnion
