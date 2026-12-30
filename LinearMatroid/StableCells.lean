import Std

/-! Dependency ideals of a reciprocal pivot matching. A shuffle
retains exactly the dots passing a price test. -/
namespace LinearMatroid.StableCells

variable {D I : Type}
def Ideal (R : D → D → Prop) (S : D → Prop) :=
  ∀ x y, R x y → S y → S x

def Inside (S T : D → Prop) := ∀ d, S d → T d

def Small (R : D → D → Prop) (size : (D → Prop) → Nat)
    (W : D → Prop) (t : Nat) (x : D) :=
  ∃ S, Ideal R S ∧ Inside S W ∧ size S ≤ t ∧ S x

/-- With arbitrary size budgets monotone under inclusion,
intersecting with the true improvements commutes with taking
the union of small ideals. -/
theorem clip (R : D → D → Prop) (size : (D → Prop) → Nat)
    (mono : ∀ S T, Inside S T → size S ≤ size T)
    (W : D → Prop) (win : Ideal R W) (t : Nat) (x : D) :
    Small R size W t x ↔ Small R size (fun _ => True) t x ∧ W x := by
  constructor
  · rintro ⟨S,h,u,b,a⟩
    exact ⟨⟨S,h,fun _ _ => trivial,b,a⟩,u x a⟩
  · rintro ⟨⟨S,h,_,b,a⟩,w⟩
    refine ⟨fun d => S d ∧ W d, ?_, fun _ k => k.2,
      Nat.le_trans (mono _ S (fun _ k => k.1)) b, a,w⟩
    exact fun i j r k => ⟨h i j r k.1,win i j r k.2⟩

variable (F : I → D → Prop)

/-- Membership in every proposed ideal containing x. -/
def before (x y : D) := ∀ i, F i x → F i y

def cell (x y : D) := before F x y ∧ before F y x

def prior (x y : D) := before F x y ∧ ¬ before F y x

theorem difference (x y : D) :
    cell F x y ↔ before F x y ∧ ¬ prior F x y := by
  unfold cell prior
  grind

theorem layers (R : D → D → Prop) (ideals : ∀ i, Ideal R (F i)) (x : D) :
    Ideal R (before F x) ∧ Ideal R (prior F x) := by
  constructor
  · exact fun a b r h i k => ideals i a b r (h i k)
  · intro a b r h
    exact ⟨fun i k => ideals i a b r (h.1 i k),
      fun bad => h.2 (fun i k => bad i (ideals i a b r k))⟩

/-- Even the uncovered cell is available. Equal profiles give
identical cells, so only one test per distinct profile is needed. -/
theorem same (x y : D) (h : cell F x y) : cell F x = cell F y := by
  funext z
  apply propext
  exact ⟨fun k => ⟨fun i a => k.1 i (h.2 i a), fun i a => h.1 i (k.2 i a)⟩,
         fun k => ⟨fun i a => k.1 i (h.1 i a), fun i a => h.2 i (k.2 i a)⟩⟩

theorem test (W : D → Prop) (i : I) :
    Inside (F i) W ↔ ∀ x, F i x → Inside (cell F x) W := by
  constructor
  · exact fun h x a y k => h y (k.1 i a)
  · exact fun h x a => h x a x ⟨fun _ k => k,fun _ k => k⟩

end LinearMatroid.StableCells
