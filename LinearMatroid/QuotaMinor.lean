import LinearMatroid.Exchange

/-! Literal deletion and contraction on flat quota lists. The mask m selects
the fixed labels, a records which of them must be kept. -/
namespace LinearMatroid.Family
open Offline Quota Decision

def rest (xs : IDs) (m : Test) := xs.filter (fun x => !m x)
def forced (xs : IDs) (m a : Test) := (xs.filter m).filter a
def restore (m a b : Test) : Test := fun x => if m x then a x else b x
def reduceRules (rs : List Rule) (f : IDs) :=
  rs.map (fun r => {r with cap := r.cap - f.countP r.mem})

theorem minor_laminar {xs : IDs} {rs : List Rule} (lam : Laminar xs rs)
    (m : Test) (f : IDs) : Laminar (rest xs m) (reduceRules rs f) := by
  intro r hr s hs
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
  exact restrict (ys:=rest xs m) lam (List.filter_sublist.subset) u hu v hv

theorem partition (xs : IDs) (m a b : Test) :
    (forced xs m a ++ (rest xs m).filter b).Perm (xs.filter (restore m a b)) := by
  have h := (List.filter_append_perm m xs).filter (restore m a b)
  rw [List.filter_append] at h
  have l : (xs.filter m).filter (restore m a b) = forced xs m a := by
    exact List.filter_congr fun x hx => by simp [restore,(List.mem_filter.mp hx).2]
  have r : (rest xs m).filter (restore m a b) = (rest xs m).filter b := by
    exact List.filter_congr fun x hx => by
      have e := (List.mem_filter.mp hx).2
      simp at e
      simp [restore,e]
  unfold rest at r
  rwa [l,r] at h

theorem minor_iff {xs : IDs} {rs : List Rule} {m a : Test}
    (ok : Allows rs (forced xs m a)) (b : Test) :
    Independent (rest xs m) (reduceRules rs (forced xs m a)) b ↔
    Independent xs rs (restore m a b) := by
  constructor
  · intro h r hr
    have z := h _ (List.mem_map_of_mem (f:=fun r : Rule =>
      {r with cap := r.cap - (forced xs m a).countP r.mem}) hr)
    dsimp at z
    rw [← (partition xs m a b).countP_eq, List.countP_append]
    have := ok r hr
    omega
  · intro h r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    have z := h s hs
    rw [← (partition xs m a b).countP_eq, List.countP_append] at z
    dsimp
    omega

/-- A correct certificate fixes the marked bits of some optimum.
Any optimum of the smaller instance can then be used. -/
theorem restore_best {xs : IDs} {rs : List Rule} {w : Weight} {m a b : Test}
    (ha : Best xs rs w a)
    (hb : Best (rest xs m) (reduceRules rs (forced xs m a)) w b) :
    Best xs rs w (restore m a b) := by
  have ok : Allows rs (forced xs m a) := fun r hr =>
    Nat.le_trans (List.filter_sublist.filter a).countP_le (ha.1 r hr)
  have self : restore m a a = a := by funext x; simp [restore]
  have feasible := (minor_iff ok a).mpr (by rw [self]; exact ha.1)
  have win := (hb.2 a feasible).2.2
  refine ⟨(minor_iff ok b).mp hb.1,fun c hc => ?_⟩
  have dom (t : Nat) : above t ((xs.filter c).map w) ≤
      above t ((xs.filter (restore m a b)).map w) := by
    apply Nat.le_trans ((ha.2 c hc).2.2 t)
    have p := partition xs m a a
    rw [self] at p
    rw [← above_perm (p.map w), ← above_perm ((partition xs m a b).map w),
      List.map_append,List.map_append,above_append,above_append]
    exact Nat.add_le_add_left (win t) _
  exact ⟨by simpa [above_zero] using dom 0,score_le dom,dom⟩

end LinearMatroid.Family
