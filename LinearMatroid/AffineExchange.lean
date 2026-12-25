import LinearMatroid.AffineOrder
namespace LinearMatroid.AffineOrder

/-- Coordinatewise inclusion of supports. -/
def inside : List Bool → List Bool → Prop
  | [], [] => True
  | a::x, b::y => (a = true → b = true) ∧ inside x y
  | _, _ => False

/-- To evaluate on y we need only the low-weight rows inside y. -/
theorem vanish (y : List Bool) (d : Nat) (f : List Bool → Bool)
    (deg : low y.length d f)
    (z : ∀ x, inside x y → wt x ≤ d → f x = false) : f y = false := by
  induction y generalizing d f with
  | nil => exact z [] trivial (Nat.zero_le _)
  | cons b y ih =>
    have base := ih d (fun x => f (false::x)) deg.1
      (fun x h t => z (false::x) ⟨by simp,h⟩ (by simpa [wt] using t))
    cases b with
    | false => exact base
    | true =>
      cases d with
      | zero => exact (deg.2 y rfl).symm.trans base
      | succ d =>
        have dif := ih d (fun x => f (false::x) ^^ f (true::x)) deg.2 (by
          intro x h t
          have a := z (false::x) ⟨by simp,h⟩ (by simp [wt]; omega)
          have b := z (true::x) ⟨by simp,h⟩ (by simp [wt]; omega)
          simp [a,b])
        simpa [base] using dif

/-- A linear functional separating y from the winning columns
except x can exist only if x lies inside y. -/
theorem exchangeInside (x y : List Bool) (d : Nat)
    (swap : ∃ f, low y.length d f ∧ f y = true ∧
      ∀ z, chosen d z → z ≠ x → f z = false) : inside x y := by
  obtain ⟨f,deg,fy,h⟩ := swap
  apply Classical.byContradiction
  intro no
  have := vanish y d f deg (fun z sub w =>
    h z ((greedy d z).mpr w) (by intro e; subst z; contradiction))
  simp [fy] at this

abbrev Pair := List Bool × List Bool
def extend (a b : Bool) (p : Pair) : Pair := (a :: p.1,b :: p.2)
def ordered : Nat → List Pair
  | 0 => [([],[])]
  | m+1 => (ordered m).map (extend false false) ++
    (ordered m).map (extend false true) ++ (ordered m).map (extend true true)

theorem ordered_size (m : Nat) : (ordered m).length = 3^m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [ordered, ih, Nat.pow_succ]; omega

theorem ordered_covers (x y : List Bool) (le : inside x y) : (x,y) ∈ ordered y.length := by
  induction y generalizing x with
  | nil => cases x with
    | nil => simp [ordered]
    | cons => contradiction
  | cons b y ih =>
    cases x with
    | nil => contradiction
    | cons a x =>
      have mem := ih x le.2
      have next (u v : Bool) : (u::x,v::y) ∈ (ordered y.length).map (extend u v) :=
        List.mem_map.mpr ⟨(x,y),mem,rfl⟩
      simp only [List.length_cons, ordered, List.mem_append]
      cases a <;> cases b
      · exact .inl (.inl (next _ _))
      · exact .inl (.inr (next _ _))
      · exact Bool.noConfusion (le.1 rfl)
      · exact .inr (next _ _)

end LinearMatroid.AffineOrder

namespace LinearMatroid.AffineOrder

theorem exchangeBound (m d : Nat) (es : List Pair) (nd : es.Nodup)
    (dim : ∀ e ∈ es, e.2.length = m)
    (swap : ∀ e ∈ es, ∃ f, low e.2.length d f ∧ f e.2 = true ∧
      ∀ z, chosen d z → z ≠ e.1 → f z = false) :
    es.length ≤ 3^m := by
  rw [← ordered_size]
  apply nd.length_le_of_subset
  rintro ⟨x,y⟩ h
  rw [← dim _ h]
  exact ordered_covers x y (exchangeInside x y d (swap _ h))

end LinearMatroid.AffineOrder
