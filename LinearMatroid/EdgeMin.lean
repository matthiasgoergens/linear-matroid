import LinearMatroid.ProjectionWidth
import LinearMatroid.SwapComponents

/-! Choosing one minimum per round to cover all one-element extensions.
Lists of nominations are stored in reverse chronological order. -/
namespace LinearMatroid.EdgeMin
open Classical ProjectionWidth
variable {α : Type}

def link (H : Mask α → Prop) (T : Mask α) : Mask α :=
  fun v => ¬ T v ∧ H (add v T)

def columns (H : Mask α → Prop) (D : Mask α) := ∃ T, D = link H T

def unseen (H : Mask α → Prop) (xs : List α) (D : Mask α) :=
  columns H D ∧ ∀ y ∈ xs, ¬ D y

def active (H : Mask α → Prop) (xs : List α) (v : α) :=
  ∃ D, unseen H xs D ∧ D v

variable {H : Mask α → Prop} {xs : List α} {v : α}

theorem grow (ch : triangular (columns H) xs) (a : active H xs v) :
    triangular (columns H) (v::xs) := by
  obtain ⟨D,⟨c,u⟩,m⟩ := a
  exact ⟨⟨D,c,m,u⟩,ch⟩

/-- Every covered column contains a nominee no dearer than any
of its members. No order assumptions are needed beyond each minimum. -/
def covered (le : α → α → Prop) (H : Mask α → Prop) (xs : List α) :=
  ∀ D, columns H D → (∃ y ∈ xs, D y) →
    ∀ z, D z → ∃ y ∈ xs, D y ∧ le y z

variable {le : α → α → Prop}

theorem step (c : covered le H xs)
    (best : ∀ z, active H xs z → le v z) : covered le H (v::xs) := by
  intro D h hit z m
  by_cases old : ∃ y ∈ xs, D y
  · obtain ⟨y,r,u⟩ := c D h old z m
    exact ⟨y,.tail _ r,u⟩
  · have dv : D v := by
      obtain ⟨y,r,s⟩ := hit
      rcases List.mem_cons.mp r with e|e
      · exact e ▸ s
      · exact (old ⟨y,e,s⟩).elim
    exact ⟨v,.head _,dv,best z ⟨D,⟨h,fun y r u => old ⟨y,r,u⟩⟩,m⟩⟩

theorem replace (c : covered le H xs) (stop : ∀ z, ¬active H xs z)
    {A : Mask α} (h : H A) (m : A v) :
    ∃ y ∈ xs, link H (SwapComponents.erase A v) y ∧ le y v := by
  let T := SwapComponents.erase A v
  have r : link H T v := by
    have e : add v T = A := by funext z; unfold T SwapComponents.erase add; grind
    exact ⟨fun k => k.2 rfl,e.symm ▸ h⟩
  have d : columns H (link H T) := ⟨T,rfl⟩
  refine c _ d ?_ _ r
  apply Classical.byContradiction
  intro no
  exact stop v ⟨_,⟨d,fun y t u => no ⟨y,t,u⟩⟩,r⟩

/-- Replace each non-nominated member once. The list todo covers
the unrepresented part of the starting hyperedge. -/
theorem compress (c : covered le H xs) (stop : ∀ z, ¬active H xs z)
    (cheap : Mask α) (down : ∀ y z, le y z → cheap z → cheap y)
    (todo : List α) (A : Mask α) (h : H A) (low : Sub A cheap)
    (all : ∀ z, A z → z ∈ xs ∨ z ∈ todo) :
    ∃ B, H B ∧ Sub B cheap ∧ ∀ z, B z → z ∈ xs := by
  induction todo generalizing A with
  | nil => exact ⟨A,h,low,fun z u => (all z u).resolve_right (by simp)⟩
  | cons v vs ih =>
    by_cases av : A v
    · obtain ⟨y,m,⟨_,new⟩,b⟩ := replace c stop h av
      refine ih _ new ?_ ?_
      · intro z t
        exact t.elim (fun e => e.symm ▸ down y v b (low v av)) (fun r => low z r.1)
      · rintro z (rfl|⟨u,n⟩)
        · exact .inl m
        · exact (all z u).imp_right (fun r => (List.mem_cons.mp r).resolve_left n)
    · exact ih A h low (fun z u => (all z u).imp_right (fun r =>
        (List.mem_cons.mp r).resolve_left (fun (e : z = v) => av (e ▸ u))))

end LinearMatroid.EdgeMin
