import Std

namespace LinearMatroid.DenseSplit

/-- Local rank bounds inherited from the sparse paving parent. -/
def Profile (a l x : Nat) : Prop :=
  min l (a-1) ≤ x ∧ (a < l → x = a)

theorem cut {d a b l r x y price : Nat}
    (hd : 64 ≤ d) (ha : a ≤ d) (hb : b ≤ d)
    (size : l+r = a+b) (dense : 2*d ≤ a+b+d/8)
    (A : Profile a l x) (B : Profile b l y) (bill : price+l = x+y) :
    min (min l r) (d/8) ≤ price := by
  unfold Profile at *
  by_cases h : l < min a b
  · omega
  by_cases j : max a b < l
  · have := A.2 (by omega)
    have := B.2 (by omega)
    omega
  omega

/-- The maximum leaf size is tracked even for unbalanced trees.
The first child is the side charged by the split. -/
inductive Tree (d : Nat) : Nat → Nat → Nat → Prop
  | leaf (n) : Tree d n 0 n
  | node {a b l r x y p q c m n}
      (ha : a ≤ d) (hb : b ≤ d) (size : l+r = a+b)
      (A : Profile a l x) (B : Profile b l y) (bill : c+l = x+y)
      (left : Tree d l p m) (right : Tree d r q n) :
      Tree d (l+r) (p+q+c) (max m n)

theorem large {d n p m : Nat} (hd : 64 ≤ d) (tree : Tree d n p m)
    (cheap : p < d/8) (dense : 2*d+p ≤ n+d/8) : n ≤ m+p := by
  induction tree with
  | leaf => omega
  | @node a b l r x y p q c m n ha hb size A B bill left right il ir =>
    have := cut hd ha hb size (by omega) A B bill
    by_cases h : l ≤ r
    · have := ir (by omega) (by omega)
      omega
    · have := il (by omega) (by omega)
      omega

theorem oneHole {d p m : Nat} (hd : 64 ≤ d) (tree : Tree d (2*d-1) p m)
    (cheap : p < d/8) : 2*d ≤ m+p+1 := by
  have := large hd tree cheap (by omega)
  omega

/-- Split a prescribed signed sum into q pair sums. -/
theorem chunks (d : Nat) (q : Nat) (s : Int)
    (lo : -((q*d : Nat) : Int) ≤ s) (hi : s ≤ ((q*d : Nat) : Int)) :
    ∃ xs : List Int, xs.length = q ∧ xs.sum = s ∧
      ∀ x ∈ xs, -(d : Int) ≤ x ∧ x ≤ d := by
  induction q generalizing s with
  | zero =>
    simp at lo hi
    exact ⟨[], rfl, by simp; omega, by simp⟩
  | succ q ih =>
    rw [Nat.succ_mul, Int.natCast_add] at lo hi
    let z := max (-(d : Int)) (min s (d : Int))
    obtain ⟨xs, len, total, bounds⟩ := ih (s-z) (by unfold z; omega) (by unfold z; omega)
    refine ⟨z::xs, by simp [len], by simp [total]; omega, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · unfold z
      omega
    exact bounds x h

def Label (d : Nat) (x : Int) := -(d : Int) ≤ x ∧ x ≤ d ∧ x ≠ 0

def Supply (d limit : Nat) (z : Int) :=
  ∀ banned : List Int, banned.length < limit →
    ∃ x y, Label d x ∧ Label d y ∧ x ≠ y ∧ x ∉ banned ∧ y ∉ banned ∧ x+y = z

theorem pack {d limit : Nat} (zs banned : List Int)
    (supply : ∀ z ∈ zs, Supply d limit z)
    (space : banned.length + 2*zs.length ≤ limit + 1) :
    ∃ xs : List Int, xs.Nodup ∧ xs.length = 2*zs.length ∧ xs.sum = zs.sum ∧
      ∀ x ∈ xs, Label d x ∧ x ∉ banned := by
  induction zs generalizing banned with
  | nil => exact ⟨[], by simp⟩
  | cons z zs ih =>
    simp only [List.length_cons] at space
    obtain ⟨x,y,lx,ly,ne,hx,hy,eq⟩ :=
      supply z (by simp) banned (by omega)
    obtain ⟨xs,nd,len,tot,ok⟩ := ih (x::y::banned)
      (fun t ht => supply t (by simp [ht])) (by simp only [List.length_cons]; omega)
    have nx : x ∉ xs := fun h => (ok x h).2 (by simp)
    have ny : y ∉ xs := fun h => (ok y h).2 (by simp)
    refine ⟨x::y::xs, by simp [ne,nx,ny,nd], by simp only [List.length_cons]; omega,
      by simp only [List.sum_cons,tot]; omega, ?_⟩
    intro t h
    simp only [List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact ⟨lx,hx⟩
    · exact ⟨ly,hy⟩
    exact ⟨(ok t h).1, fun ht => (ok t h).2 (by simp [ht])⟩

/-- A rectangle without a mutual exchange is covered by at most s
failed exchanges per column at G and s per row at H. -/
theorem rectangle {x y s m : Nat} (hx : x ≤ m) (hy : y ≤ m)
    (cover : x*y ≤ s*y + s*x) : x+y ≤ m+2*s := by
  apply Classical.byContradiction
  intro h
  rcases Nat.le_total x y with hxy | hyx
  · have hlt := Nat.mul_lt_mul_of_pos_right (show s+s < x by omega)
      (show 0 < y by omega)
    have := Nat.mul_le_mul_left s hxy
    rw [Nat.add_mul] at hlt
    omega
  · have hlt := Nat.mul_lt_mul_of_pos_right (show s+s < y by omega)
      (show 0 < x by omega)
    have := Nat.mul_le_mul_left s hyx
    rw [Nat.add_mul,Nat.mul_comm y x] at hlt
    omega

end LinearMatroid.DenseSplit
