import LinearMatroid.InducedExchange

namespace LinearMatroid.Runnable.ExchangeCuts

/-- Restriction to a whole component preserves its basis exchanges. -/
theorem componentExact {r : List Nat → Nat} (law : Lawful r) {C L B g : List Nat}
    (nd : L.Nodup) (b : Basis r C L B) (hg : g ∈ components r C L) :
    g ⊆ L ∧ g.Nodup ∧ (∀ x y, Exchange r C L B x y → (x ∈ g ↔ y ∈ g)) ∧
    ∃ D, Basis r C g D ∧
      ∀ x y, Exchange r C g D x y ↔ Exchange r C L B x y ∧ x ∈ g ∧ y ∈ g := by
  have perm := ComponentFold.components_perm r C L
  have sub : g ⊆ L := fun _ h => perm.mem_iff.mp (List.mem_flatten.mpr ⟨g, hg, h⟩)
  obtain ⟨s,t,eq⟩ := List.append_of_mem hg
  have all := perm.nodup_iff.mpr nd
  rw [eq,List.flatten_append,List.flatten_cons,List.nodup_append,List.nodup_append] at all
  obtain ⟨_,⟨ng,_,post⟩,pre⟩ := all
  let p := fun x => decide (x ∈ g)
  have constant : ComponentFold.constant p (components r C L) := by
    rw [eq]
    intro l hl x hx y hy
    have separate (h : l ∈ s ∨ l ∈ t) (z : Nat) (hz : z ∈ l) : z ∉ g := by
      intro zg
      rcases h with hs | ht
      · exact pre z (List.mem_flatten.mpr ⟨l,hs,hz⟩) z (List.mem_append.mpr (.inl zg)) rfl
      exact post z zg z (List.mem_flatten.mpr ⟨l,ht,hz⟩) rfl
    rw [List.mem_append,List.mem_cons] at hl
    by_cases h : l = g
    · subst l; simp [p,hx,hy]
    have sep := separate (by grind)
    simp [p,sep x hx,sep y hy]
  have tightG := (tight law b p).mpr fun x y e py =>
    ((components_basis law b p).mp constant x y e).trans py
  have child := (children law b tightG).1
  have mem (z : Nat) : z ∈ L.filter p ↔ z ∈ g := by
    simp [p]
    exact fun h => sub h
  have closed : ∀ x y, Exchange r C L B x y → (x ∈ g ↔ y ∈ g) := by
    intro x y e
    simpa [p] using (components_basis law b p).mp constant x y e
  refine ⟨sub, ng, closed, B.filter p, ⟨fun _ h => (mem _).mp (child.1 h), child.2.1,
    child.2.2.1, child.2.2.2.trans (law.ext _ _ ?_)⟩, ?_⟩
  · intro z
    simp only [List.mem_append,mem]
  intro x y
  have bridge : Exchange r C g (B.filter p) x y ↔
      Exchange r C (L.filter p) (B.filter p) x y := by simp only [Exchange,mem]
  rw [bridge,lowEdges law b tightG]
  simp [p]

theorem componentMinor {r : List Nat → Nat} (law : Lawful r) {C L B g : List Nat}
    (nd : L.Nodup) (b : Basis r C L B) (hg : g ∈ components r C L) :
    g ⊆ L ∧ g.Nodup ∧ ∃ D, Basis r C g D ∧
      ∀ x y, Exchange r C g D x y → Exchange r C L B x y := by
  obtain ⟨sub,ng,_,D,base,edges⟩ := componentExact law nd b hg
  exact ⟨sub,ng,D,base,fun x y e => ((edges x y).mp e).1⟩

end LinearMatroid.Runnable.ExchangeCuts
