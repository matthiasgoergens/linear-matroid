import LinearMatroid.HiddenFrame

/-! Two graphic filters when all labels have at most two endpoints
    modulo arbitrary known predecessors. The root is none. -/
namespace LinearMatroid.PredecessorForest
open HiddenFrame
variable {α : Type} {M : Rank α} {D U Y : Mask α} {x a b : α}

def ground (M : Rank α) (Y : Mask α) : Option α → Prop
  | none => True
  | some a => Sp M Y a

/-- A path of available edges identifies the ground status of its ends
    even after adding arbitrary extra labels. -/
def linked (M : Rank α) (D : Mask α) (s t : Option α) :=
  ∀ Y, Sub D Y → (ground M Y s ↔ ground M Y t)

def edge (M : Rank α) (D : Mask α) (x : α) (s t : Option α) :=
  ∀ Y, Sub D Y →
    (ground M Y s → ground M Y t → Sp M Y x) ∧
    (Sp M Y x → (ground M Y s ↔ ground M Y t))

theorem pair (span : Sp M (add a (add b D)) x)
    (first : ¬ Sp M (add b D) x) (second : ¬ Sp M (add a D) x) :
    edge M D x (some a) (some b) := by
  have flip : Sp M (add b (add a D)) x := by
    rw [show add b (add a D) = add a (add b D) by funext i; simp [add,or_left_comm]]
    exact span
  intro Y sub
  simp only [ground]
  constructor
  · intro sa sb
    exact substSpan (b := b) (substSpan (b := a)
      (up span (by unfold Sub add at *; grind))
      (up sa (fun _ h => .inr h))) sb
  · intro sx
    constructor
    · intro sa
      exact substSpan (b := a) (substSpan (b := x)
        (up (exch flip second) (by unfold Sub add at *; grind))
        (up sx (fun _ h => .inr h))) sa
    · intro sb
      exact substSpan (b := b) (substSpan (b := x)
        (up (exch span first) (by unfold Sub add at *; grind))
        (up sx (fun _ h => .inr h))) sb

theorem root (span : Sp M (add a D) x) (fresh : ¬ Sp M D x) :
    edge M D x (some a) none := by
  intro Y sub
  simp only [ground]
  exact ⟨fun sa _ => substSpan (b := a) (up span (by unfold Sub add at *; grind)) sa,
    fun sx => ⟨fun _ => trivial, fun _ => substSpan (b := x)
      (up (exch span fresh) (by unfold Sub add at *; grind)) sx⟩⟩

variable {s t v : Option α}

theorem member (h : Y x) : Sp M Y x := by
  have eq : add x Y = Y := by funext i; simp [add]; grind
  unfold Sp
  rw [eq]
  exact Nat.le_refl _

theorem along (e : edge M D x s t) (sub : Sub D U) (h : U x) :
    linked M U s t := by
  intro Y hy
  exact (e Y (fun i hi => hy i (sub i hi))).2 (member (hy _ h))

theorem join (l : linked M U s t) (r : linked M U t v) : linked M U s v :=
  fun Y h => (l Y h).trans (r Y h)

/-- For a chord use just the path, its dependencies and the chord's own
    dependencies, even if many other labels are cheaper. -/
theorem chord (e : edge M D x (some a) t) (sub : Sub D U)
    (path : linked M U (some a) t) (fresh : ¬ Sp M U x) :
    edge M U x (some a) none := by
  apply root _ fresh
  have h : Sub U (add a U) := fun _ p => .inr p
  have sa : ground M (add a U) (some a) := member (.inl rfl : add a U a)
  exact (e _ (fun i p => h i (sub i p))).1 sa ((path _ h).mp sa)

/-- In the second graph every cycle contains the root, since the
    non-root edges are in the first forest. -/
theorem rejected (e : edge M D x s t) (sub : Sub D Y)
    (l : linked M Y s none) (r : linked M Y t none) : Sp M Y x :=
  (e Y sub).1 ((l Y (fun _ p => p)).mpr trivial) ((r Y (fun _ p => p)).mpr trivial)

/-- Scaled comparison bill. The sample consumes nine times its size
    in units of the record rate. -/
theorem bill (rows rank kept certified sample : Nat)
    (cap : kept ≤ rows) (spanning : rank ≤ kept)
    (filter : kept ≤ certified + 18*(kept-rank)) (size : 18*sample ≤ kept) :
    rank + 18*sample ≤ 2*certified + 35*(rows-rank) := by omega

end LinearMatroid.PredecessorForest
