import LinearMatroid.Family
import LinearMatroid.Single

namespace LinearMatroid.Family
open Offline Quota Decision

def Independent (xs : IDs) (rs : List Rule) (a : Test) := Allows rs (xs.filter a)

theorem empty (xs : IDs) (rs : List Rule) : Independent xs rs (fun _ => false) := by
  have h : xs.filter (fun _ => false) = [] := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp [Independent,Allows,h]

theorem submask {xs : IDs} {a b : Test} (h : Inside xs a b) :
    (xs.filter a).Sublist (xs.filter b) := by
  have eq : (xs.filter b).filter a = xs.filter a := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x hx
    cases e : a x
    · simp
    · simp [h x hx e]
  exact eq ▸ (List.filter_sublist (p := a) (l := xs.filter b))

theorem hereditary {xs : IDs} {rs : List Rule} {a b : Test}
    (h : Inside xs a b) (hb : Independent xs rs b) : Independent xs rs a :=
  fun r hr => Nat.le_trans (submask h).countP_le (hb r hr)

/-- A threshold optimum on a three-valued objective suffices for augmentation.
Priority 2 protects A. Priority 1 ensures at least |B| choices from A ∪ B. -/
theorem augment {xs : IDs} {rs : List Rule} (nd : xs.Nodup) (lam : Laminar xs rs)
    {a b : Test} (ha : Independent xs rs a) (hb : Independent xs rs b)
    (lt : (xs.filter a).length < (xs.filter b).length) :
    ∃ x ∈ xs, b x = true ∧ a x = false ∧
      Independent xs rs (fun y => a y || decide (y = x)) := by
  let w : Weight := fun x => if a x then 2 else if b x then 1 else 0
  obtain ⟨c,_,_,solve⟩ := linear xs rs nd lam
  let m := execute w c
  have opt : Best xs rs w m := solve w
  have two := (opt.2 a ha).2.2 2
  have one := (opt.2 b hb).2.2 1
  have p2 : (fun x => decide (2 ≤ w x)) = a := by
    funext x; cases ea : a x <;> cases eb : b x <;> simp [w,ea,eb]
  have p1 : (fun x => decide (1 ≤ w x)) = (fun x => a x || b x) := by
    funext x; cases ea : a x <;> cases eb : b x <;> simp [w,ea,eb]
  rw [above_filter,above_filter,p2] at two
  rw [above_filter,above_filter,p1] at one
  have selfA : (xs.filter a).filter a = xs.filter a :=
    List.filter_eq_self.mpr (fun _ h => (List.mem_filter.mp h).2)
  have selfB : (xs.filter b).filter (fun x => a x || b x) = xs.filter b :=
    List.filter_eq_self.mpr (fun _ h => by simp [(List.mem_filter.mp h).2])
  rw [selfA] at two
  rw [selfB] at one
  have sa : ((xs.filter m).filter a).Sublist (xs.filter a) := List.filter_sublist.filter _
  have eq := sa.eq_of_length (Nat.le_antisymm sa.length_le two)
  have protect : Inside xs a m := by
    intro x hx ax
    have h : x ∈ xs.filter a := List.mem_filter.mpr ⟨hx,ax⟩
    rw [←eq] at h
    exact (List.mem_filter.mp (List.mem_filter.mp h).1).2
  by_cases found : ∃ x ∈ xs, b x = true ∧ a x = false ∧ m x = true
  · obtain ⟨x,hx,bx,ax,mx⟩ := found
    refine ⟨x,hx,bx,ax,hereditary (b:=m) ?_ opt.1⟩
    intro y hy e
    simp only [Bool.or_eq_true,decide_eq_true_eq] at e
    rcases e with ay|rfl
    · exact protect y hy ay
    · exact mx
  · have h : Inside (xs.filter m) (fun x => a x || b x) a := by
      intro x hx e
      obtain ⟨ix,mx⟩ := List.mem_filter.mp hx
      cases ax : a x
      · simp [ax] at e
        exact (found ⟨x,ix,e,ax,mx⟩).elim
      · rfl
    have z := (submask h).length_le
    rw [eq] at z
    omega

end LinearMatroid.Family
