import LinearMatroid.TwoSampleLift

/-! Variable-width groups.  f is the rounded-down minimum count,
c the rounded-up target size. The volume lemma charges a short
certificate only at the first group of each four-group block. -/
namespace LinearMatroid.LocalPivots
open Two.Sample

theorem scale {g q p k f n c : Nat} (small : q ≤ g*p)
    (floor : g*f ≤ k) (ceil : n ≤ g*c) :
    min n (q-k) ≤ g * min c (p-f) := by
  rcases Nat.le_total c (p-f) with a|a
  · rw [Nat.min_eq_left a]; omega
  · rw [Nat.min_eq_right a,Nat.mul_sub]; omega

theorem legal {g q s k f n c : Nat} (small : q ≤ g*s) (fits : k+n ≤ q)
    (floor : g*f ≤ k) (tight : ∀ a, a < c → g*a < n) (pos : 0 < g) :
    f+c ≤ s := by
  have fs : f ≤ s := Nat.le_of_mul_le_mul_left (by omega : g*f ≤ g*s) pos
  by_cases h : s-f < c
  · have z := tight _ h
    rw [Nat.mul_sub] at z
    omega
  omega

theorem propagate {u v : View} {g k n f c : Nat} (h : Protect u v)
    (mon : u.lo.live ≤ u.hi.live) (cnt : u.lo.rejected ≤ u.hi.rejected)
    (small : u.lo.live ≤ g*v.lo.live) (floor : g*f ≤ k)
    (tight : ∀ a, a < c → g*a < n) (pos : 0 < g) :
    Protect (more u k n) (more v f c) := by
  have stay (r : u.rej) : (more u k n).rej := by
    simp only [View.rej,more] at r ⊢
    omega
  constructor
  · intro d
    by_cases r : v.rej
    · exact stay (h.rejected r)
    have j : v.live ∧ v.lo.live < f := by
      simp only [View.rej,View.live,more] at r d ⊢
      omega
    rcases h.undecided j.1 with a|a
    · exact stay a
    have := Nat.mul_lt_mul_of_pos_left j.2 pos
    simp only [View.live,View.rej,more] at a ⊢
    omega
  · intro d
    have j : v.live ∧ v.lo.live - f < c := by
      simp only [View.live,more] at d ⊢
      omega
    rcases h.undecided j.1 with a|a
    · exact .inl (stay a)
    have z := tight _ j.2
    rw [Nat.mul_sub] at z
    simp only [View.live,View.rej,more] at a ⊢
    omega

theorem volume {m d h g reps blocks hits marks : Nat}
    (big : m ≤ 2*d) (few : 16*(g*h) ≤ m)
    (sample : g*reps ≤ m + g*h)
    (first : 4*(g*blocks) ≤ m + 4*(g*h))
    (pops : d ≤ g*hits + g*h)
    (cert : g*hits ≤ marks + g*blocks) :
    m ≤ 8*marks ∧ 16*(g*reps) ≤ 17*m := by omega

theorem rounding (k n g : Nat) (pos : 0 < g) :
    g*(k/g) ≤ k ∧ k < g*(k/g) + g ∧
    n ≤ g*((n+g-1)/g) ∧ ∀ a, a < (n+g-1)/g → g*a < n := by
  have u (x : Nat) : g*(x/g) ≤ x ∧ x < g*(x/g)+g := by
    have := Nat.mod_add_div x g
    have := Nat.mod_lt x pos
    omega
  have a := u k
  have b := u (n+g-1)
  refine ⟨a.1,a.2,by omega,?_⟩
  intro i hi
  have r := Nat.mul_le_mul_left g (show i+1 ≤ (n+g-1)/g from hi)
  rw [Nat.mul_succ] at r
  omega

end LinearMatroid.LocalPivots

namespace LinearMatroid.LocalPivots

/-- At most 33 representatives per batch on average, even as the
problem shrinks. -/
theorem adaptive {m h reps : Nat} (hh : 0 < h) (hm : 16*h ≤ m)
    (sample : let g := m/(16*h); g*reps ≤ m + g*h) :
    let g := m/(16*h)
    1 ≤ g ∧ 16*(g*h) ≤ m ∧ reps ≤ 33*h := by
  let g := m/(16*h)
  change g*reps ≤ m + g*h at sample
  have a : 1 ≤ g := (Nat.le_div_iff_mul_le (by omega : 0 < 16*h)).mpr (by omega)
  have b : 16*(g*h) ≤ m := by
    rw [Nat.mul_left_comm]
    exact Nat.div_mul_le_self m (16*h)
  have c : m < 16*(g*h) + 16*h := by
    have z := (rounding m 0 (16*h) (by omega)).2.1
    rw [Nat.mul_assoc 16, Nat.mul_comm h] at z
    exact z
  have d := Nat.mul_le_mul_right h a
  refine ⟨a,b,Nat.le_of_mul_le_mul_left ?_ a⟩
  rw [Nat.mul_left_comm g]
  omega

end LinearMatroid.LocalPivots
