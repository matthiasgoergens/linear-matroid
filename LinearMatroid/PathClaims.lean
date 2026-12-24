import LinearMatroid.ChainClaims

/-! Charging heavy opposite endpoints to a small number of sorted paths. -/
namespace LinearMatroid.PathClaims
open Classical ChainClaims
noncomputable section
variable {α β : Type}

def arc (a b : Nat) :=
  a = b ∨ (a % 2 = 1 ∧ b % 2 = 0 ∧ a ≤ b+1 ∧ b ≤ a+1)

theorem through {a b c : Nat} (h : arc a b) (g : arc b c) :
    (a = b ∨ b = c) ∧ arc a c := by
  unfold arc at *
  omega

theorem window {a b : Nat} (h : arc a b) : b ≤ a+1 ∧ a ≤ b+1 := by
  unfold arc at h
  omega

theorem last (p : α → α → Prop) (refl : ∀ x, p x x)
    (l : List α) (sorted : l.Pairwise p) (frequent : α → Prop)
    (nonempty : ∃ x ∈ l, frequent x) :
    ∃ y ∈ l, frequent y ∧ ∀ x ∈ l, frequent x → p x y := by
  induction l with
  | nil => simp at nonempty
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    by_cases e : ∃ z ∈ xs, frequent z
    · obtain ⟨y,m,f,t⟩ := ih tail e
      refine ⟨y,.tail _ m,f,?_⟩
      intro z h g
      rcases List.mem_cons.mp h with rfl|u
      · exact head y m
      · exact t z u g
    obtain ⟨z,m,f⟩ := nonempty
    have eq : z = x := (List.mem_cons.mp m).resolve_right fun u => e ⟨z,u,f⟩
    refine ⟨x,.head _,eq ▸ f,?_⟩
    intro v h g
    rcases List.mem_cons.mp h with rfl|u
    · exact refl _
    exact False.elim (e ⟨v,u,g⟩)

/-- At z, a record either escapes or reaches some path. -/
theorem via (pool : List β) (paths : List α) (d : Nat)
    (hit escape : β → Prop) (meets : α → β → Prop)
    (pos : 0 < pool.length)
    (big : pool.length ≤ d * count pool hit)
    (small : 2*d * count pool escape < pool.length)
    (route : ∀ r ∈ pool, hit r → escape r ∨ ∃ a ∈ paths, meets a r) :
    ∃ a ∈ paths, pool.length ≤ 2*d*paths.length * count pool (meets a) := by
  let anyPath := fun r => ∃ a ∈ paths, meets a r
  have b := Nat.le_trans (mono pool (p := hit) (q := fun r => escape r ∨ anyPath r) route)
    (join pool escape anyPath)
  have c := Nat.mul_le_mul_left (2*d) b
  rw [Nat.mul_add,Nat.mul_assoc 2 d (count pool hit)] at c
  have lower : pool.length ≤ 2*d * count pool anyPath := by omega
  let rs := pool.filter (fun r => @decide (anyPath r) (propDecidable _))
  have sz : rs.length = count pool anyPath := rfl
  have nz : 0 < rs.length := by
    by_cases h : rs.length = 0
    · rw [← sz,h,Nat.mul_zero] at lower; omega
    omega
  have cov (r : β) (m : r ∈ rs) : ∃ a ∈ paths, meets a r :=
    @of_decide_eq_true (anyPath r) (propDecidable _) (List.mem_filter.mp m).2
  obtain ⟨a,m,h⟩ := heavy rs paths meets cov nz
  have sub : count rs (meets a) ≤ count pool (meets a) :=
    (List.Sublist.filter _ List.filter_sublist).length_le
  refine ⟨a,m,?_⟩
  rw [Nat.mul_assoc (2*d)]
  rw [← sz] at lower
  exact Nat.le_trans lower (Nat.mul_le_mul_left _ (Nat.le_trans h (Nat.mul_le_mul_left _ sub)))

end
end LinearMatroid.PathClaims
