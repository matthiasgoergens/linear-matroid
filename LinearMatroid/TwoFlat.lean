import LinearMatroid.TwoResults
import LinearMatroid.TwoCompileFamily

/-! Statements on an unstructured finite ground list. -/
namespace LinearMatroid.TwoFamily
open Offline Decision TwoExchange

theorem linear (xs : IDs) (rs : List Rule) (k : Nat) (nd : xs.Nodup) (lam : Laminar xs rs)
    (feasible : ∃ a : Test, Allows rs (xs.filter a) ∧ (xs.filter a).length = k) :
    ∃ c, localTo xs c ∧ depth c ≤ 11264*xs.length ∧ ∀ w, Best xs rs k w (execute w c) :=
  of_solver 11264 Two.solve xs rs k nd lam feasible

/-- Fixed-size feasible subsets, in arbitrary order. -/
def Member (xs : IDs) (rs : List Rule) (k : Nat) (b : Bag) :=
  b ⊆ xs ∧ b.Nodup ∧ Allows rs b ∧ b.length = k

private theorem vac {xs : IDs} {rs : List Rule} {k : Nat} {b : Bag}
    (h : Member xs rs k b) : EmptyOK xs rs := by
  intro r hr e
  have z : b.countP r.mem = 0 := List.countP_eq_zero.mpr (fun x hx => e x (h.1 hx))
  rw [←z]
  exact h.2.2.1 r hr

theorem member_iff {xs : IDs} {rs : List Rule} {s : Tree} (nd : xs.Nodup)
    (R : Represents xs xs rs s) (k : Nat) (b : Bag) :
    Member xs rs k b ↔ Basis s k b := by
  constructor
  · rintro ⟨sub,db,h,e⟩
    let m : Test := fun i => decide (i ∈ b)
    have p : b.Perm (xs.filter m) := by
      rw [List.perm_ext_iff_of_nodup db (nd.filter m)]
      intro x
      simp only [List.mem_filter,m,decide_eq_true_eq]
      exact ⟨fun hx => ⟨sub hx,hx⟩,fun z => z.2⟩
    have a : Allows rs (xs.filter m) := fun r hr => by rw [←p.countP_eq]; exact h r hr
    exact ⟨fits_perm (R.complete m (root_iff.mpr a)) p,e⟩
  · intro h
    obtain ⟨sub,db⟩ := distinct h.1 (R.perm.nodup_iff.mpr nd)
    exact ⟨fun _ hx => R.perm.subset (sub hx),db,root_iff.mp (R.sound b h.1),h.2⟩

theorem strongly_orderable {xs : IDs} {rs : List Rule} {k : Nat} {a b : Bag}
    (nd : xs.Nodup) (lam : Laminar xs rs) (ha : Member xs rs k a) (hb : Member xs rs k b) :
    ∃ p : Pairs, a.Perm (p.map Prod.fst) ∧ b.Perm (p.map Prod.snd) ∧
      (p.map Prod.fst).Nodup ∧ (p.map Prod.snd).Nodup ∧
      ∀ f, Member xs rs k (p.map (pick f)) := by
  by_cases ne : xs = []
  · subst xs
    have ea := List.eq_nil_of_subset_nil ha.1
    have eb := List.eq_nil_of_subset_nil hb.1
    subst a b
    exact ⟨[],.refl _,.refl _,.nil,.nil,fun _ => ha⟩
  obtain ⟨s,R⟩ := hierarchy nd ne lam (vac ha)
  obtain ⟨p,l,r,u,v,h⟩ := TwoExchange.strongly_orderable (R.perm.nodup_iff.mpr nd)
    ((member_iff nd R k a).mp ha) ((member_iff nd R k b).mp hb)
  exact ⟨p,l,r,u,v,fun f => (member_iff nd R k _).mpr (h f)⟩

theorem exchange {xs : IDs} {rs : List Rule} {k : Nat} {a b : Bag}
    (nd : xs.Nodup) (lam : Laminar xs rs) (ha : Member xs rs k a) (hb : Member xs rs k b)
    {x : Nat} (hx : x ∈ a) (out : x ∉ b) :
    ∃ y ∈ b, y ∉ a ∧ Member xs rs k (y :: a.erase x) := by
  obtain ⟨s,R⟩ := hierarchy nd (List.ne_nil_of_mem (ha.1 hx)) lam (vac ha)
  obtain ⟨y,m,e,h⟩ := TwoExchange.exchange (R.perm.nodup_iff.mpr nd)
    ((member_iff nd R k a).mp ha) ((member_iff nd R k b).mp hb) hx out
  exact ⟨y,m,e,(member_iff nd R k _).mpr h⟩


def Attainable (xs : IDs) (rs : List Rule) (k : Nat) :=
  ∃ a : Test, Allows rs (xs.filter a) ∧ (xs.filter a).length = k

theorem attainable_iff {xs : IDs} {rs : List Rule} {s : Tree} (nd : xs.Nodup)
    (R : Represents xs xs rs s) (k : Nat) :
    Attainable xs rs k ↔ TwoCompile.viable s = true ∧
      TwoCompile.lower s ≤ k ∧ k ≤ TwoCompile.upper s := by
  rw [← TwoCompile.feasible_iff]
  constructor
  · rintro ⟨a,h,e⟩
    exact ⟨_,R.complete a (root_iff.mpr h),e⟩
  rintro ⟨b,h⟩
  obtain ⟨sub,d,ok,e⟩ := (member_iff nd R k b).mpr h
  let a : Test := fun i => decide (i ∈ b)
  have p : (xs.filter a).Perm b := by
    rw [List.perm_ext_iff_of_nodup (nd.filter a) d]
    intro x
    simp only [List.mem_filter,a,decide_eq_true_eq]
    exact ⟨fun z => z.2,fun hx => ⟨sub hx,hx⟩⟩
  exact ⟨a,fun r hr => by rw [p.countP_eq]; exact ok r hr,p.length_eq.trans e⟩

/-- Choose the maximum size before consulting any weights. -/
theorem maximum (xs : IDs) (rs : List Rule) (nd : xs.Nodup) (lam : Laminar xs rs)
    (feasible : ∃ k, Attainable xs rs k) :
    ∃ k, (∀ j, Attainable xs rs j → j ≤ k) ∧ ∃ c, localTo xs c ∧
      depth c ≤ 11264*xs.length ∧ ∀ w, Best xs rs k w (execute w c) := by
  obtain ⟨k,a,h,e⟩ := feasible
  by_cases ne : xs = []
  · subst xs
    refine ⟨k,?_,linear [] rs k nd lam ⟨a,h,e⟩⟩
    rintro j ⟨b,_,q⟩
    simp at q
    omega
  have m : Member xs rs k (xs.filter a) := ⟨List.filter_sublist.subset,nd.filter _,h,e⟩
  obtain ⟨s,R⟩ := hierarchy nd ne lam (vac m)
  obtain ⟨ok,l,u⟩ := (attainable_iff nd R k).mp ⟨a,h,e⟩
  exact ⟨TwoCompile.upper s,fun j hj => ((attainable_iff nd R j).mp hj).2.2,
    linear xs rs _ nd lam ((attainable_iff nd R _).mpr ⟨ok,Nat.le_trans l u,Nat.le_refl _⟩)⟩

end LinearMatroid.TwoFamily
