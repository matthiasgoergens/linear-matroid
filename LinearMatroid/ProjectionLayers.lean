import LinearMatroid.SecondChoice

namespace LinearMatroid.ProjectionLayers
variable {α β : Type}

/-- A live column cannot meet an annihilator support just once.
This implication passes to arbitrary unions, unlike even parity. -/
def safe (edge : α → β → Prop) (live : β → Prop) (S : α → Prop) :=
  ∀ x, live x → ∀ i, S i → edge i x → ∃ j, S j ∧ edge j x ∧ j ≠ i

def cover (sets : List (α → Prop)) (i : α) := ∃ S ∈ sets, S i

theorem unionSafe (edge : α → β → Prop) (live : β → Prop)
    (sets : List (α → Prop)) (ok : ∀ S ∈ sets, safe edge live S) :
    safe edge live (cover sets) := by
  rintro x hx i ⟨S,mem,si⟩ hit
  obtain ⟨j,sj,e,n⟩ := ok S mem x hx i si hit
  exact ⟨j,⟨S,mem,sj⟩,e,n⟩

/-- A new projected winner has a separating functional, which
vanishes on live columns. This is the support-level implication. -/
theorem touch (sets : List (α → Prop)) (edge : α → β → Prop) (x : β)
    (sep : ∃ S ∈ sets, ∃ i, S i ∧ edge i x) :
    ∃ i, cover sets i ∧ edge i x := by
  obtain ⟨S,m,i,h,e⟩ := sep
  exact ⟨i,⟨S,m,h⟩,e⟩

/-- Accumulate supports without assuming any global expansion beyond
the cap. The induction prevents the union jumping past the cap. -/
theorem smallUnion (edge : α → β → Prop) (live : β → Prop)
    (w : (α → Prop) → Nat) (cap floor step h : Nat)
    (empty : w (fun _ => False) = 0)
    (sub : ∀ S T, w (fun x => S x ∨ T x) ≤ w S + w T)
    (room : max floor (2*h) + step ≤ cap)
    (expand : ∀ S, safe edge live S → floor ≤ w S → w S ≤ cap → w S ≤ 2*h)
    (sets : List (α → Prop)) (ok : ∀ S ∈ sets, safe edge live S)
    (size : ∀ S ∈ sets, w S ≤ step) :
    w (cover sets) ≤ max floor (2*h) := by
  induction sets with
  | nil =>
    have eq : cover ([] : List (α → Prop)) = (fun _ => False) := by
      funext i; simp [cover]
    rw [eq,empty]; omega
  | cons S sets ih =>
    specialize ih (fun T m => ok T (List.mem_cons_of_mem _ m))
      (fun T m => size T (List.mem_cons_of_mem _ m))
    have eq : cover (S :: sets) = (fun x => S x ∨ cover sets x) := by
      funext i; simp [cover]
    have a := sub S (cover sets)
    rw [←eq] at a
    have b := size S (by simp)
    have c := expand _ (unionSafe edge live (S :: sets) ok)
    omega

theorem charge (q h floor hits : Nat)
    (all : hits ≤ 2*q)
    (few : 6*h < q → hits ≤ 4 * max (2*floor) (2*h)) :
    hits ≤ 12*h + 8*floor := by
  by_cases a : 6*h < q
  · specialize few a; omega
  · omega

end LinearMatroid.ProjectionLayers
