import LinearMatroid.TwoFlat

/-! A rank-three set system which no laminar family of interval rules
on the same labels can describe. A rule excluding a single triple
while allowing its one-element swaps must separate the triple from
its complement, regardless of which endpoint of the interval fails. -/
namespace LinearMatroid.QuotaCrossing
open Offline TwoFamily

def ground : IDs := [0,1,2,3,4,5]

/-- Every triple except {0,1,2} and {0,3,4}, in any order. -/
def Basis (b : IDs) :=
  b ⊆ ground ∧ b.Nodup ∧ b.length = 3 ∧
    ¬ (0 ∈ b ∧ 1 ∈ b ∧ 2 ∈ b) ∧ ¬ (0 ∈ b ∧ 3 ∈ b ∧ 4 ∈ b)

/-- Five swaps suffice to force the entire split on six labels. -/
theorem forced {rs : List Rule} {a b c d e f : Nat}
    (bad : ¬ Allows rs [a,b,c])
    (ad : Allows rs [d,b,c]) (ae : Allows rs [e,b,c]) (af : Allows rs [f,b,c])
    (bd : Allows rs [a,d,c]) (cd : Allows rs [a,b,d]) :
    ∃ r ∈ rs, r.mem b = r.mem a ∧ r.mem c = r.mem a ∧
      r.mem d = !r.mem a ∧ r.mem e = !r.mem a ∧ r.mem f = !r.mem a := by
  obtain ⟨r,hr,fail⟩ : ∃ r ∈ rs, ¬r.ok ([a,b,c].countP r.mem) := by
    apply Classical.byContradiction
    intro none
    exact bad fun r hr => Classical.byContradiction fun h => none ⟨r,hr,h⟩
  have miss {x y z : Nat} (good : Allows rs [x,y,z]) :
      [a,b,c].countP r.mem ≠ [x,y,z].countP r.mem :=
    fun eq => fail (eq.symm ▸ good r hr)
  have h1 : r.mem a ≠ r.mem d := fun h => miss ad (by simp [List.countP_cons,h])
  have h2 : r.mem a ≠ r.mem e := fun h => miss ae (by simp [List.countP_cons,h])
  have h3 : r.mem a ≠ r.mem f := fun h => miss af (by simp [List.countP_cons,h])
  have h4 : r.mem b ≠ r.mem d := fun h => miss bd (by simp [List.countP_cons,h])
  have h5 : r.mem c ≠ r.mem d := fun h => miss cd (by simp [List.countP_cons,h])
  exact ⟨r,hr,by grind⟩

theorem no_laminar :
    ¬ ∃ rs : List Rule, Laminar ground rs ∧
      ∀ b, Member ground rs 3 b ↔ Basis b := by
  rintro ⟨rs,lam,spec⟩
  have good (b : IDs) (h : Basis b) : Allows rs b := ((spec b).mpr h).2.2.1
  have bad₁ : ¬Allows rs [0,1,2] := by
    intro h
    have h' := (spec _).mp ⟨by decide,by decide,h,rfl⟩
    exact h'.2.2.2.1 (by decide)
  have bad₂ : ¬Allows rs [0,3,4] := by
    intro h
    have h' := (spec _).mp ⟨by decide,by decide,h,rfl⟩
    exact h'.2.2.2.2 (by decide)
  obtain ⟨r,hr,r1,_,r3,_,r5⟩ := forced bad₁ (d:=3) (e:=4) (f:=5)
    (good _ (by unfold Basis; decide)) (good _ (by unfold Basis; decide))
    (good _ (by unfold Basis; decide)) (good _ (by unfold Basis; decide))
    (good _ (by unfold Basis; decide))
  obtain ⟨s,hs,s3,_,s1,_,s5⟩ := forced bad₂ (d:=1) (e:=2) (f:=5)
    (good _ (by unfold Basis; decide)) (good _ (by unfold Basis; decide))
    (good _ (by unfold Basis; decide)) (good _ (by unfold Basis; decide))
    (good _ (by unfold Basis; decide))
  have split := lam r.upper (List.mem_map_of_mem hr) s.upper (List.mem_map_of_mem hs)
  simp only [Family.Inside,Family.Apart,Rule.upper,ground,List.forall_mem_cons,
    r1,r3,r5,s1,s3,s5] at split
  cases a : r.mem 0 <;> cases b : s.mem 0 <;> simp [a,b] at split

end LinearMatroid.QuotaCrossing
