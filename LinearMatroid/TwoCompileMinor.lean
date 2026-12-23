import LinearMatroid.TwoCompileFamily
import LinearMatroid.DualQuota

/-! Dual and minor closure at fixed size. A feasible fixing may
simultaneously contract the fixed winners and delete fixed losers. -/
namespace LinearMatroid.TwoFamily
open Offline
open Family (neg forced restore rest)

def Basis (xs : IDs) (rs : List Rule) (k : Nat) (a : Test) :=
  Allows rs (xs.filter a) ∧ (xs.filter a).length = k

def dual (xs : IDs) (rs : List Rule) :=
  rs.map (fun r => ⟨r.mem,xs.countP r.mem - r.hi,xs.countP r.mem - r.lo⟩ : Rule → Rule)

def reduce (rs : List Rule) (f : IDs) :=
  rs.map (fun r => ⟨r.mem,r.lo - f.countP r.mem,r.hi - f.countP r.mem⟩ : Rule → Rule)

private theorem adjust {xs : IDs} {rs : List Rule} (lam : Laminar xs rs)
    (g : Rule → Rule) (same : ∀ r, (g r).mem = r.mem) : Laminar xs (rs.map g) := by
  intro a ha b hb
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hb
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
  simp only [Rule.upper,same]
  exact lam _ (List.mem_map_of_mem hu) _ (List.mem_map_of_mem hv)

theorem dual_laminar {xs : IDs} {rs : List Rule} (lam : Laminar xs rs) :
    Laminar xs (dual xs rs) := adjust lam _ (fun _ => rfl)

theorem minor_laminar {xs : IDs} {rs : List Rule} (lam : Laminar xs rs) (m : Test) (f : IDs) :
    Laminar (rest xs m) (reduce rs f) :=
  adjust (Family.restrict (ys:=rest xs m) lam List.filter_sublist.subset) _ (fun _ => rfl)

theorem dual_basis {xs : IDs} {rs : List Rule} {k : Nat} (feasible : ∃ b, Basis xs rs k b)
    (a : Test) : Basis xs (dual xs rs) (xs.length-k) (neg a) ↔ Basis xs rs k a := by
  obtain ⟨b,h,e⟩ := feasible
  have n := List.length_filter_le b xs
  have p : (xs.filter a ++ xs.filter (neg a)).Perm xs := List.filter_append_perm a xs
  have l := p.length_eq
  rw [List.length_append] at l
  constructor
  · rintro ⟨g,d⟩
    refine ⟨fun r hr => ?_,by omega⟩
    have q := g _ (List.mem_map_of_mem (f:=fun r : Rule =>
      (⟨r.mem,xs.countP r.mem - r.hi,xs.countP r.mem - r.lo⟩ : Rule)) hr)
    have lo := (h _ hr).1
    have le : (xs.filter b).countP r.mem ≤ xs.countP r.mem := List.filter_sublist.countP_le
    have z := p.countP_eq r.mem
    rw [List.countP_append] at z
    simp only [Rule.ok] at q ⊢
    omega
  · rintro ⟨g,d⟩
    refine ⟨fun r hr => ?_,by omega⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    have z := p.countP_eq u.mem
    rw [List.countP_append] at z
    have q := g _ hu
    simp only [Rule.ok] at q ⊢
    omega

theorem minor_basis {xs : IDs} {rs : List Rule} {k : Nat} {m a : Test}
    (feasible : ∃ c, Basis xs rs k (restore m a c)) (b : Test) :
    Basis (rest xs m) (reduce rs (forced xs m a)) (k-(forced xs m a).length) b ↔
      Basis xs rs k (restore m a b) := by
  obtain ⟨c,h,e⟩ := feasible
  have p := Family.partition xs m a b
  have q := Family.partition xs m a c
  have n := p.length_eq
  have l := q.length_eq
  rw [List.length_append] at n l
  constructor
  · rintro ⟨g,d⟩
    refine ⟨fun r hr => ?_,by omega⟩
    have u := g _ (List.mem_map_of_mem (f:=fun r : Rule =>
      (⟨r.mem,r.lo - (forced xs m a).countP r.mem,r.hi - (forced xs m a).countP r.mem⟩ : Rule)) hr)
    have v := h _ hr
    simp only [Rule.ok] at u v ⊢
    rw [← q.countP_eq,List.countP_append] at v
    rw [← p.countP_eq,List.countP_append]
    omega
  · rintro ⟨g,d⟩
    refine ⟨fun r hr => ?_,by omega⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    have z := g _ hu
    simp only [Rule.ok] at z ⊢
    rw [← p.countP_eq,List.countP_append] at z
    omega

end LinearMatroid.TwoFamily
