import LinearMatroid.LocalSort

/-! A two-test cover at each step of the increasing median sweep. -/
namespace LinearMatroid.BandSweep
open Classical ChainClaims
noncomputable section
variable {V Z Y : Type}

/-- Witness levels need only one high and one low implication. -/
theorem high (p : V → V → Prop)
    (trans : ∀ a b c, p a b → p b c → p a c)
    (z y h : V) (H : V → Prop) (m : H h) (u : p z h) (v : p h y)
    (a b : V) (mn : ∀ w, H w → p z w → p a w)
    (mx : ∀ w, H w → p w y → p w b) :
    p a y ∧ p z b := by
  exact ⟨trans _ _ _ (mn h m u) v,trans _ _ _ u (mx h m v)⟩

/-- Two low paths can be followed backwards as well as forwards. -/
theorem nearby (dist : V → V → Nat) (sym : ∀ a b, dist a b = dist b a)
    (tri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    (r : Nat) (s z w y t : V)
    (a : dist s y ≤ r) (b : dist z y ≤ r) (c : dist s t ≤ r) (d : dist w t ≤ r) :
    dist z w ≤ 4*r := by
  have := tri z y w
  have := tri y s w
  have := tri s t w
  have := sym y s
  have := sym t w
  omega

/-- If two nominees can cover every row touching a large chunk,
iteration costs at most twice the reciprocal chunk mass. -/
theorem sweep (pool : List Y) (k : Nat) (pos : 0 < pool.length)
    (row : Z → Y → Prop) (valid : V → Prop) (hit : Z → V → Prop)
    (step : ∀ zs : List Z, zs ≠ [] →
      ∃ chunk : Y → Prop, ∃ tests : List V,
        pool.length ≤ k * count pool chunk ∧ tests.length ≤ 2 ∧
        (∀ v ∈ tests, valid v) ∧
        (∀ y ∈ pool, chunk y → ∃ z ∈ zs, row z y) ∧
        (∀ z ∈ zs, (∃ y ∈ pool, row z y ∧ chunk y) → ∃ v ∈ tests, hit z v))
    (zs : List Z) :
    ∃ tests : List V, tests.length ≤ 2*k ∧ (∀ v ∈ tests, valid v) ∧
      ∀ z ∈ zs, ∃ v ∈ tests, hit z v := by
  suffices ∀ n : Nat, ∀ (live : Y → Prop) (l : List Z),
      k * count pool live ≤ n * pool.length →
      (∀ z ∈ l, ∀ y ∈ pool, row z y → live y) →
      ∃ tests : List V, tests.length ≤ 2*n ∧ (∀ v ∈ tests, valid v) ∧
        ∀ z ∈ l, ∃ v ∈ tests, hit z v by
    apply this k (fun _ => True) zs _ (by simp)
    exact Nat.mul_le_mul_left _ (List.length_filter_le _ _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro live l mass contained
    by_cases em : l = []
    · exact ⟨[],by simp [em]⟩
    obtain ⟨chunk,t,large,few,good,used,cover⟩ := step l em
    let rest := fun y => live y ∧ ¬chunk y
    let rem := l.filter fun z => decide (¬ ∃ v ∈ t, hit z v)
    have stays (z : Z) (mz : z ∈ rem) (y : Y) (my : y ∈ pool) (e : row z y) : rest y := by
      have h : z ∈ l ∧ ¬∃ v ∈ t, hit z v := by simpa only [rem,List.mem_filter,decide_eq_true_eq] using mz
      exact ⟨contained z h.1 y my e,fun u => h.2 (cover z h.1 ⟨y,my,e,u⟩)⟩
    -- Every chosen chunk must lie in the union of the remaining rows.
    have below (y : Y) (m : y ∈ pool) (u : chunk y) : live y := by
      obtain ⟨z,r,e⟩ := used y m u
      exact contained z r y m e
    have dis (xs : List Y) (s : xs ⊆ pool) :
        count xs rest + count xs chunk ≤ count xs live := by
      induction xs with
      | nil => simp [count]
      | cons y xs step =>
        have a := step fun _ m => s (.tail _ m)
        have b := below y (s (.head _))
        unfold count at *
        by_cases u : live y <;> by_cases v : chunk y <;>
          have w : rest y ↔ live y ∧ ¬chunk y := Iff.rfl <;>
          simp only [List.filter_cons,w,u,v] at * <;> simp at * <;> omega
    have le := Nat.le_trans (Nat.mul_le_mul_left _ (dis pool (fun _ h => h))) mass
    rw [Nat.mul_add] at le
    have nn : 0 < n := by cases n <;> simp at * <;> omega
    have pay : k * count pool rest ≤ (n-1)*pool.length := by
      rw [Nat.sub_mul,Nat.one_mul]; omega
    obtain ⟨ts,sz,g,h⟩ := ih (n-1) (by omega) rest rem pay stays
    refine ⟨t++ts,by rw [List.length_append]; omega,?_,?_⟩
    · intro v m
      exact (List.mem_append.mp m).elim (good v) (g v)
    · intro z r
      by_cases u : ∃ v ∈ t, hit z v
      · obtain ⟨v,m,e⟩ := u
        exact ⟨v,List.mem_append_left _ m,e⟩
      obtain ⟨v,m,e⟩ := h z (List.mem_filter.mpr ⟨r,decide_eq_true u⟩)
      exact ⟨v,List.mem_append_right _ m,e⟩

end
end LinearMatroid.BandSweep

namespace LinearMatroid.BandSweep
open ChainClaims
variable {V : Type}

/-- One step of the sweep. P is the learned preorder, including a
bottom sentinel for missing predecessors. The low-contact maximum
is a real label because the chosen source itself touches the chunk. -/
theorem twoTests (P : V → V → Prop) (tr : ∀ u v w, P u v → P v w → P u w)
    (pool : List V) (k : Nat) (rows : List V)
    (low high : V → V → Prop) (chunk upper : V → Prop)
    (A B : V → V) (bottom q w : V)
    (a : ∀ z ∈ rows, P z (A z) ∧ ∀ y, high z y → P (A z) y)
    (b : ∀ z ∈ rows, ∀ y, high z y → P z (B y) ∧ B y ≠ bottom)
    (target : ∀ z ∈ rows, pool.length ≤ k * count pool (high z))
    (mass : pool.length ≤ k * count pool upper)
    (first : ∀ y, chunk y → P (B y) q ∧ (q = bottom → B y = bottom))
    (last : ∀ y, upper y → q ≠ bottom → P q y)
    (chosen : w ∈ rows)
    (mx : ∀ z ∈ rows, ∀ y, chunk y → low z y → P (A z) (A w)) :
    ∃ tests : List V, tests.length ≤ 2 ∧
      (∀ v ∈ tests, pool.length ≤ k * count pool (P v)) ∧
      ∀ z ∈ rows, ∀ y, chunk y → low z y ∨ high z y → ∃ v ∈ tests, P z v := by
  classical
  have cost := Nat.le_trans (target w chosen) (Nat.mul_le_mul_left k
    (mono pool (p := high w) (q := P (A w)) (fun y _ h => (a w chosen).2 y h)))
  have lt (z : V) (m : z ∈ rows) (y : V) (c : chunk y) (l : low z y) :
      P z (A w) := tr _ _ _ (a z m).1 (mx z m y c l)
  by_cases e : q = bottom
  · refine ⟨[A w],by simp,?_,?_⟩
    · simpa using cost
    · intro z m y c h
      exact ⟨A w,.head _,lt z m y c (h.resolve_right fun r =>
        (b z m y r).2 ((first y c).2 e))⟩
  · refine ⟨[A w,q],by simp,?_,?_⟩
    · have f := Nat.le_trans mass (Nat.mul_le_mul_left k
        (mono pool (p := upper) (q := P q) (fun y _ h => last y h e)))
      simp [cost,f]
    · rintro z m y c (l|h)
      · exact ⟨A w,.head _,lt z m y c l⟩
      exact ⟨q,by simp,tr _ _ _ (b z m y h).1 (first y c).1⟩

end LinearMatroid.BandSweep
