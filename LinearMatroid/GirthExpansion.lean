import LinearMatroid.ConflictPacking
import LinearMatroid.BallGrowth
namespace LinearMatroid.GirthExpansion
open ConflictPacking

/-- One expansion step with rational exponent a/b, clearing denominators. -/
theorem growth {a b n s t u i j : Nat} (pos : 0 < a) (ab : a ≤ b)
    (split : t + u = n) (hn : 0 < n) (inside : s^a ≤ i^b) (outside : u^a ≤ j^b)
    (small : (i+j)^b ≤ n^a) :
    n^(b-a) * s^a ≤ t^b := by
  have bn : b ≠ 0 := by omega
  have lo : u * (i+j) ≤ n * j := by
    apply (Nat.pow_le_pow_iff_left bn).mp
    rw [Nat.mul_pow,Nat.mul_pow]
    calc
      _ ≤ u^b * n^a := Nat.mul_le_mul_left _ small
      _ = u^(b-a) * n^a * u^a := by rw [Nat.mul_right_comm, Nat.pow_sub_mul_pow u ab]
      _ ≤ n^(b-a) * n^a * j^b :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)) outside
      _ = _ := by rw [Nat.pow_sub_mul_pow n ab]
  have hi : n*i ≤ t*(i+j) := by
    rw [← split, Nat.add_mul] at lo ⊢
    rw [Nat.mul_add] at lo ⊢
    omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := a) hn)
  rw [Nat.mul_right_comm, Nat.pow_sub_mul_pow n ab]
  calc
    _ ≤ n^b * i^b := Nat.mul_le_mul_left _ inside
    _ = (n*i)^b := (Nat.mul_pow ..).symm
    _ ≤ (t*(i+j))^b := Nat.pow_le_pow_left hi _
    _ ≤ _ := by rw [Nat.mul_pow]; exact Nat.mul_le_mul_left _ small

variable {V : Type}
def Large (e : V → V → Prop) (l : List V) (a b : Nat) :=
  ∃ z : List V, z ⊆ l ∧ Ordered e z ∧ l.length^a ≤ z.length^b

def Good (e : V → V → Prop) (l : List V) (a b : Nat) :=
  ∀ w : List V, w ⊆ l → w.Nodup → w.length < l.length → Large e w a b

variable {e : V → V → Prop} {l : List V} {a b : Nat}
theorem expand (pos : 0 < a) (ab : a ≤ b) (nd : l.Nodup)
    (minimal : Good e l a b) (bad : ¬ Large e l a b)
    (S T : V → Bool) (start : ∃ x ∈ l, S x = true)
    (incl : ∀ x ∈ l, S x = true → T x = true)
    (cut : (∀ x ∈ l, ∀ y ∈ l, S x = true → T y = false → ¬ e x y) ∨
      (∀ x ∈ l, ∀ y ∈ l, S x = true → T y = false → ¬ e y x)) :
    l.length^(b-a) * (l.filter S).length^a ≤ (l.filter T).length^b := by
  let U := fun x => !T x
  obtain ⟨v,hv,sv⟩ := start
  have tv := incl v hv sv
  have upper : (l.filter U).length < l.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨v,hv,by simp [U,tv]⟩
  have ls := List.length_filter_le S l
  by_cases full : (l.filter S).length = l.length
  · have eq : (l.filter T).length = l.length := by
      have sub : l.filter S ⊆ l.filter T := by
        intro x hx
        obtain ⟨h,g⟩ := List.mem_filter.mp hx
        exact List.mem_filter.mpr ⟨h,incl x h g⟩
      have := List.Nodup.length_le_of_subset (nd.filter S) sub
      have := List.length_filter_le T l
      omega
    rw [full,eq,Nat.pow_sub_mul_pow _ ab]; exact Nat.le_refl _
  obtain ⟨i,si,oi,li⟩ := minimal _ List.filter_sublist.subset (nd.filter S) (by omega)
  obtain ⟨j,sj,oj,lj⟩ := minimal _ List.filter_sublist.subset (nd.filter U) upper
  have len := (List.filter_append_perm T l).length_eq
  rw [List.length_append] at len
  apply growth pos ab len (List.length_pos_of_mem hv) li lj
  have both (x) (hx : x ∈ i) (y) (hy : y ∈ j) :
      x ∈ l ∧ y ∈ l ∧ S x = true ∧ T y = false ∧ x ≠ y := by
    obtain ⟨x1,x2⟩ := List.mem_filter.mp (si hx)
    obtain ⟨y1,y2⟩ := List.mem_filter.mp (sj hy)
    simp [U] at y2
    exact ⟨x1,y1,x2,y2,by have := incl x x1 x2; grind⟩
  have ii := List.Subset.trans si List.filter_sublist.subset
  have jj := List.Subset.trans sj List.filter_sublist.subset
  apply Nat.le_of_not_lt
  intro h
  apply bad
  rcases cut with f | f
  · refine ⟨j ++ i,by intro x; simp; grind, List.pairwise_append.mpr ⟨oj,oi,?_⟩,
      by rw [List.length_append, Nat.add_comm]; omega⟩
    intro y hy x hx
    obtain ⟨u,v,g,k,ne⟩ := both x hx y hy
    exact ⟨Ne.symm ne, f x u y v g k⟩
  · refine ⟨i ++ j,by intro x; simp; grind, List.pairwise_append.mpr ⟨oi,oj,?_⟩,
      by rw [List.length_append]; omega⟩
    intro x hx y hy
    obtain ⟨u,v,g,k,ne⟩ := both x hx y hy
    exact ⟨ne, f x u y v g k⟩

def Ball (e : V → V → Prop) (v : V) : Nat → V → Prop
  | 0, y => v = y
  | t+1, y => Ball e v t y ∨ ∃ x, Ball e v t x ∧ e x y

theorem center (v : V) (r : Nat) : Ball e v r v := by
  induction r with
  | zero => rfl
  | succ _ ih => exact Or.inl ih

open Classical in
noncomputable def mask (e : V → V → Prop) (v : V) (r : Nat) (x : V) := decide (Ball e v r x)

@[simp] theorem mem_mask (x v : V) (r : Nat) : mask e v r x = true ↔ Ball e v r x := by
  simp [mask]

variable {r : Nat}
theorem wide (pos : 0 < a) (ab : a ≤ b) (nd : l.Nodup)
    (minimal : Good e l a b) (bad : ¬ Large e l a b)
    (rad : 3^(b^r) * l.length^(a^r) < 4^(b^r))
    (v : V) (hv : v ∈ l) (f : V → V → Prop) (dir : f = e ∨ f = flip e) :
    3*l.length < 4*(l.filter (mask f v r)).length := by
  apply BallGrowth.large l.length a b r (fun i => (l.filter (mask f v i)).length)
    (List.length_pos_of_mem hv) pos ab _ _ rad
  · exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hv,(mem_mask _ _ _).mpr (center _ _)⟩)
  · intro i _
    apply expand pos ab nd minimal bad _ _ ⟨v,hv,(mem_mask _ _ _).mpr (center _ _)⟩
    · intro x _ h
      exact (mem_mask _ _ _).mpr (Or.inl ((mem_mask _ _ _).mp h))
    have no (x : V) (_ : x ∈ l) (y : V) (_ : y ∈ l)
        (h : mask f v i x = true) (g : mask f v (i+1) y = false) : ¬ f x y := by
      intro edge
      have hh : Ball f v (i+1) y := Or.inr ⟨x,(mem_mask _ _ _).mp h,edge⟩
      have eq := (mem_mask _ _ _).mpr hh
      simp [g] at eq
    rcases dir with rfl|rfl
    · exact Or.inl no
    · exact Or.inr no

/-- In and out balls around each vertex meet only at the center.
Absence of directed cycles of length at most 2r suffices. -/
def Separated (e : V → V → Prop) (l : List V) (r : Nat) :=
  ∀ v ∈ l, ∀ x ∈ l, Ball e v r x → Ball (flip e) v r x → x = v

theorem girth {l : List V} (pos : 0 < a) (ab : a ≤ b) (nd : l.Nodup)
    (rad : 3^(b^r) * l.length^(a^r) < 4^(b^r)) (sep : Separated e l r) :
    Large e l a b := by
  classical
  by_cases easy : l.length ≤ 1
  · cases l with
    | nil => exact ⟨[],by simp,by simp [Ordered],by simp [Nat.zero_pow pos]⟩
    | cons x xs =>
      have z : xs = [] := by simp at easy; exact easy
      subst xs
      exact ⟨[x],by simp,by simp [Ordered],by simp⟩
  have minimal : Good e l a b := by
    intro w sub wn lt
    have rr := Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left (3^(b^r)) (Nat.pow_le_pow_left (Nat.le_of_lt lt) (a^r))) rad
    exact girth pos ab wn rr (fun v hv x hx => sep v (sub hv) x (sub hx))
  apply Classical.byContradiction
  intro bad
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil l (show l ≠ [] by intro h; simp [h] at easy)
  have fw := wide pos ab nd minimal bad rad v hv e (.inl rfl)
  have bw := wide pos ab nd minimal bad rad v hv (flip e) (.inr rfl)
  let A := mask e v r
  let B := mask (flip e) v r
  have sub : l.filter B ⊆ v :: l.filter (fun x => !A x) := by
    intro x hx
    obtain ⟨xl,xb⟩ := List.mem_filter.mp hx
    by_cases h : A x = true
    · exact List.mem_cons.mpr (.inl (sep v hv x xl ((mem_mask _ _ _).mp h) ((mem_mask _ _ _).mp xb)))
    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨xl,by simp [h]⟩)
  have sum := (List.filter_append_perm A l).length_eq
  have le := List.Nodup.length_le_of_subset (nd.filter B) sub
  rw [List.length_append] at sum
  rw [List.length_cons] at le
  unfold A B at *
  omega
termination_by l.length

end LinearMatroid.GirthExpansion

namespace LinearMatroid.GirthExpansion
open ConflictPacking Runnable Runnable.ExchangeCuts

/-- Two-step connections on the remaining X labels only. -/
def residualGraph (rank : List Nat → Nat) (C E X Y K L : List Nat) (i j : Nat) :=
  i ∈ L ∧ j ∈ L ∧ link rank C E X Y K i j

theorem powerBound {rank : List Nat → Nat} {C E X Y : List Nat} (law : Lawful rank)
    (bx : Basis rank C E X) (by' : Basis rank C E Y)
    (dis : ∀ x ∈ X, x ∉ Y) (K L : List Nat) (sub : L ⊆ X) (nd : L.Nodup)
    (loops : ∀ i ∈ L, ¬ link rank C E X Y K i i)
    {a b r : Nat} (pos : 0 < a) (ab : a ≤ b)
    (rad : 3^(b^r) * L.length^(a^r) < 4^(b^r))
    (sep : Separated (residualGraph rank C E X Y K L) L r) :
    L.length ^ a ≤ K.length ^ b := by
  obtain ⟨w,sw,ord,sz⟩ := girth pos ab nd rad sep
  refine Nat.le_trans sz (Nat.pow_le_pow_left (rank_cap law bx by' dis K L sub loops w sw ?_) b)
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  have z := List.pairwise_iff_getElem.mp ord i j hi hj lt
  exact ⟨z.1,fun e => z.2 ⟨sw (List.getElem_mem hj),sw (List.getElem_mem hi),e⟩⟩

end LinearMatroid.GirthExpansion
