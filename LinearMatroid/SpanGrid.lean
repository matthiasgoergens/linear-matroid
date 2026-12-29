import LinearMatroid.SpanForecast

/-! Prefix closures with ties. The settled set C need not contain
all labels whose buckets are known. -/
namespace LinearMatroid.SpanGrid
open LocalTimes TreeSpans SpanForecast
variable {α : Type} {M : Rank α} {w lo : α → Nat} {C P : Mask α}
variable (xs : List α) (full : ∀ x, x ∈ xs)
include full

/-- Through a completed cut the settled subset gives the entire
closure, including when the prefix is empty or has ties. -/
theorem cutSpan (ok : safe M w C P) {i : Nat}
    (later : ∀ y, P y → i < w y) (x : α) :
    spans M (cut w C i) x ↔ spans M (fun y => w y ≤ i) x := by
  constructor
  · exact fun h g => h (Rank.smaller (fun _ p => p.2) g)
  intro h
  apply through xs full h
  intro y hy
  by_cases c : C y
  · exact flat xs full (fun _ p => p) ⟨c,hy⟩ rfl
  intro g
  apply ok y c (fun p => Nat.not_lt.mpr hy (later y p))
  exact Rank.smaller (fun _ p => ⟨p.1,Nat.le_trans (Nat.le_of_lt p.2) hy⟩) g

/-- Closure is preserved even after adjoining an arbitrary subset
of a bucket, as required for evaluating slice minors. -/
theorem extend (ok : safe M w C (fun _ => False)) (i : Nat) (A : Mask α) (x : α) :
    spans M (fun y => cut w C i y ∨ A y) x ↔
      spans M (fun y => w y ≤ i ∨ A y) x := by
  constructor
  · exact fun h g => h (Rank.smaller (fun _ p => p.imp And.right id) g)
  intro h
  apply through xs full h
  rintro y (hy | hy)
  · have sp := (cutSpan xs full ok (i := i) (fun _ p => False.elim p) y).mpr
      (flat xs full (fun _ p => p) hy rfl)
    exact fun g => sp (Rank.smaller (fun _ p => .inl p) g)
  · exact flat xs full (fun _ p => p) (.inr hy) rfl

/-- A final threshold test identifies every slice nonloop. -/
theorem active (ok : safe M w C (fun _ => False)) {x : α} {t : Nat}
    (pos : 0 < w x) (time : ∀ i, t ≤ i ↔ spans M (cut w C i) x) :
    t ≤ w x ∧ (w x ≤ t ↔ ¬ spans M (fun y => w y < w x) x) := by
  have exactTime (i : Nat) : t ≤ i ↔ spans M (fun y => w y ≤ i) x :=
    (time i).trans (cutSpan xs full ok (fun _ h => False.elim h) x)
  have self := (exactTime (w x)).mpr
    (flat xs full (fun _ p => p) (Nat.le_refl _) rfl)
  have e : (fun y => w y < w x) = (fun y => w y ≤ w x - 1) := by
    funext y; apply propext; omega
  rw [e, ← exactTime]
  omega

/-- Each non-boosted right miss forces a discard on the next visit,
even with a forecast anywhere between first span and arrival. -/
theorem expires (ok : safe M w C P) {x : α}
    (valid : ∀ y, P y → lo y < w y) (first : ∀ y, P y → lo x ≤ lo y)
    {t f : Nat} (sp : spans M (fun y => w y ≤ t) x)
    (forecast : t ≤ f) (unpaid : f ≤ lo x) :
    spans M (cut w C (lo x)) x :=
  complete xs full ok valid first (Nat.le_trans forecast unpaid) sp

omit full

/-- Among known exchange neighbours, an internal neighbour identifies
the date without transmitting an index. This remains true for any
degree-realisation component that contains such a vertex. -/
theorem anchor {b : α → Nat} {E : α → α → Prop} {U K : Mask α}
    (ordered : ∀ x y, E x y → b x ≤ b y)
    (same : ∀ x y, U x → U y → b x = b y) {x y : α} (ux : U x)
    (ky : K y) (eq : b x = b y) (z : α) (uz : U z) :
    (E x y → (∃ v, K v ∧ E x v ∧ b v = b z) ∧
      ∀ v, K v → E x v → b z ≤ b v) ∧
    (E y x → (∃ v, K v ∧ E v x ∧ b v = b z) ∧
      ∀ v, K v → E v x → b v ≤ b z) := by
  have e := same x z ux uz
  constructor
  · intro a
    exact ⟨⟨y,ky,a,by omega⟩, fun v _ h => by have := ordered x v h; omega⟩
  · intro a
    exact ⟨⟨y,ky,a,by omega⟩, fun v _ h => by have := ordered v x h; omega⟩

end LinearMatroid.SpanGrid
