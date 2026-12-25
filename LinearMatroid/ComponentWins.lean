import LinearMatroid.ComponentMinor

namespace LinearMatroid.Runnable.ExchangeCuts

/-- The marginal of a component element is unchanged by cheaper
elements outside the component. -/
theorem component_wins {r : List Nat → Nat} (law : Lawful r) (w : Nat → Nat)
    {C L g : List Nat} (nd : L.Nodup) (hg : g ∈ components r C L)
    {x : Nat} (hx : x ∈ g) : Wins r w C g x ↔ Wins r w C L x := by
  have perm := ComponentFold.components_perm r C L
  have sub : g ⊆ L := fun _ h => perm.mem_iff.mp (List.mem_flatten.mpr ⟨g, hg, h⟩)
  obtain ⟨s,t,eq⟩ := List.append_of_mem hg
  have all := perm.nodup_iff.mpr nd
  rw [eq,List.flatten_append,List.flatten_cons,List.nodup_append,List.nodup_append] at all
  obtain ⟨_,⟨_,_,post⟩,pre⟩ := all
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
  let D := L.filter (fun y => !p y)
  have dec := (components_cut law C L p).mp constant
  have inside : r (L.filter p ++ C) = r (g ++ C) := by
    apply law.ext
    intro y
    simp [p]
    have imp : y ∈ g → y ∈ L := fun hy => sub hy
    grind
  have union : r (D ++ (g ++ C)) = r (L ++ C) := by
    apply law.ext
    intro y
    simp [D,p]
    have imp : y ∈ g → y ∈ L := fun hy => sub hy
    grind
  rw [inside, ← union] at dec
  change r (g ++ C) + r (D ++ C) = _ at dec
  let A := below w g x ++ C
  let B := below w L x ++ C
  have ca : C ⊆ A := fun _ h => List.mem_append.mpr (.inr h)
  have xag : x :: A ⊆ g ++ C := by
    intro y
    simp [A,below]
    grind
  have ab : A ⊆ B := by
    intro y
    simp [A,B,below]
    have imp : y ∈ g → y ∈ L := fun hy => sub hy
    grind
  have bd : B ⊆ D ++ A := by
    intro y
    simp [D,A,B,p,below]
    grind
  have upper := blockDiminish law D ca
  have lower := blockDiminish law D xag
  have rearrange : r (D ++ x :: A) = r (x :: (D ++ A)) := by
    apply law.ext
    intro y
    simp
    grind
  rw [rearrange] at lower
  have localGain := law.diminish x A B (fun _ h => ab h)
  have outerGain := law.diminish x B (D ++ A) (fun _ h => bd h)
  simp only [Wins,gain,decide_eq_true_eq]
  change r A < r (x :: A) ↔ r B < r (x :: B)
  omega

end LinearMatroid.Runnable.ExchangeCuts
