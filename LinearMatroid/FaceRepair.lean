import LinearMatroid.SplitWidth

/-! Nearest base in one slice of a submodular face, in integral units. -/
namespace LinearMatroid.FaceRepair
open Classical SplitWidth
noncomputable section
variable {α : Type}

abbrev Price (α : Type) := Mask α → Nat
def top : Mask α := fun _ => True
def bot : Mask α := fun _ => False
def ModPrice (a : Price α) : Prop :=
  a bot = 0 ∧ (∀ A B, le A B → a A ≤ a B) ∧
  ∀ A B, a (meet A B) + a (join A B) = a A + a B
def SubCost (h : Price α) : Prop :=
  h bot = 0 ∧ ∀ A B, h (meet A B) + h (join A B) ≤ h A + h B

theorem tight (h a : Price α) (sub : SubCost h) (ma : ModPrice a)
    (feas : ∀ A, a A ≤ h A) (l : List α) :
    ∃ T, a T = h T ∧ ∀ i ∈ l, (∃ A, A i ∧ a A = h A) → T i := by
  induction l with
  | nil => exact ⟨bot,ma.1.trans sub.1.symm,by simp⟩
  | cons i l ih =>
    obtain ⟨T,eq,all⟩ := ih
    by_cases z : ∃ A : Mask α, A i ∧ a A = h A
    · obtain ⟨A,ai,e⟩ := z
      refine ⟨join A T, ?_, fun j m hj => ?_⟩
      · have := ma.2.2 A T
        have := sub.2 A T
        have := feas (meet A T)
        have := feas (join A T)
        omega
      · rcases List.mem_cons.mp m with rfl|m
        · exact .inl ai
        · exact .inr (all j m hj)
    · refine ⟨T,eq,fun j m hj => ?_⟩
      rcases List.mem_cons.mp m with rfl|m
      · exact (z hj).elim
      · exact all j m hj

def bump (a : Price α) (i : α) : Price α := fun A => a A + if A i then 1 else 0

theorem more (a : Price α) (i : α) (ma : ModPrice a) : ModPrice (bump a i) := by
  refine ⟨by simp [bump,bot,ma.1], ?_, ?_⟩
  · intro A B s
    have := ma.2.1 A B s
    have := s i
    unfold bump
    split <;> split <;> grind
  · intro A B
    have := ma.2.2 A B
    unfold bump
    by_cases u : A i <;> by_cases v : B i <;>
      simp only [show meet A B i ↔ A i ∧ B i from Iff.rfl,
        show join A B i ↔ A i ∨ B i from Iff.rfl,u,v] <;> simp <;> omega

/-- Grow to maximality subject to two submodular ceilings, starting from a feasible price. -/
theorem fill (h w a : Price α) (sh : SubCost h) (sw : SubCost w)
    (l : List α) (all : ∀ i, i ∈ l) (ma : ModPrice a)
    (ok : ∀ A, a A ≤ h A ∧ a A ≤ w A) :
    ∃ y T U, ModPrice y ∧ (∀ A, y A ≤ h A ∧ y A ≤ w A) ∧
      (∀ A B, le A B → a B + y A ≤ y B + a A) ∧
      y T = h T ∧ y U = w U ∧ join T U = top := by
  obtain ⟨T,et,ct⟩ := tight h a sh ma (fun A => (ok A).1) l
  obtain ⟨U,eu,cu⟩ := tight w a sw ma (fun A => (ok A).2) l
  by_cases done : join T U = top
  · exact ⟨a,T,U,ma,ok,fun _ _ _ => Nat.le_refl _,et,eu,done⟩
  have ex : ∃ i, ¬ (T i ∨ U i) := by
    apply Classical.byContradiction
    intro H
    exact done (by funext i; exact propext ⟨fun _ => trivial,fun _ => Classical.byContradiction (fun h => H ⟨i,h⟩)⟩)
  obtain ⟨i,miss⟩ := ex
  have good : ∀ A, bump a i A ≤ h A ∧ bump a i A ≤ w A := by
    intro A
    have := ok A
    unfold bump
    split
    next hi =>
      have p : a A ≠ h A := fun e => miss (.inl (ct i (all i) ⟨A,hi,e⟩))
      have q : a A ≠ w A := fun e => miss (.inr (cu i (all i) ⟨A,hi,e⟩))
      omega
    next => omega
  obtain ⟨y,S,V,my,feas,inc,rest⟩ := fill h w (bump a i) sh sw l all (more a i ma) good
  refine ⟨y,S,V,my,feas,fun A B s => ?_,rest⟩
  have p := inc A B s
  have := s i
  unfold bump at p
  split at p <;> split at p <;> grind
termination_by h top - a top
decreasing_by
  have := (good top).1
  rw [show bump a i top = a top + 1 by simp [bump,top]] at *
  omega

theorem diffMono (y w : Price α) (my : ModPrice y) (mw : ModPrice w)
    (ub : ∀ A, y A ≤ w A) (A B : Mask α) (s : le A B) :
    y B + w A ≤ w B + y A := by
  let D : Mask α := fun i => B i ∧ ¬ A i
  have m : meet A D = bot := by funext i; simp [meet,D,bot]; grind
  have j : join A D = B := by
    funext i
    have := s i
    simp [join,D]
    grind
  have p := my.2.2 A D
  have q := mw.2.2 A D
  rw [m,j,my.1] at p
  rw [m,j,mw.1] at q
  have := ub D
  omega

/-- Clip the demand w to a feasible y and extend y to a base z.
The total removed equals the maximum subset overload, attained at T. -/
theorem repair (h w : Price α) (sh : SubCost h) (mw : ModPrice w)
    (l : List α) (all : ∀ i, i ∈ l) :
    ∃ y z T, ModPrice y ∧ ModPrice z ∧ (∀ A, y A ≤ w A ∧ y A ≤ z A ∧ z A ≤ h A) ∧
      z top = h top ∧ w top + h T = y top + w T ∧
      ∀ A, w A + y top ≤ h A + w top := by
  have sw : SubCost w := ⟨mw.1,fun A B => Nat.le_of_eq (mw.2.2 A B)⟩
  have mz : ModPrice (fun _ : Mask α => 0) :=
    ⟨rfl,fun _ _ _ => Nat.le_refl _,fun _ _ => rfl⟩
  obtain ⟨y,T,U,my,ok,_,et,eu,cover⟩ := fill h w _ sh sw l all mz
    (fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩)
  obtain ⟨z,A,B,mb,good,inc,ea,eb,c⟩ := fill h h y sh sh l all my
    (fun i => ⟨(ok i).1,(ok i).1⟩)
  have price := diffMono y w my mw (fun i => (ok i).2)
  have loss (D : Mask α) := price D top (fun _ _ => trivial)
  refine ⟨y,z,T,my,mb,fun i => ⟨(ok i).2,?_,(good i).1⟩,?_,?_,fun i => ?_⟩
  · have := inc bot i (fun _ p => False.elim p)
    rw [my.1,mb.1] at this
    omega
  · have p := mb.2.2 A B
    have q := sh.2 A B
    rw [c] at p q
    have := (good (meet A B)).1
    have := (good top).1
    omega
  · have p := my.2.2 T U
    have q := mw.2.2 T U
    rw [cover] at p q
    have := (ok (meet T U)).2
    have := loss T
    omega
  · have := loss i
    have := (ok i).1
    omega

end
end LinearMatroid.FaceRepair
