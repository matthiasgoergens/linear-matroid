import LinearMatroid.CycleSweep

/-! BASIS_PRICE.md. A family of linear objectives covering a priced
support. Each objective may have its own domain of feasible answers. -/
namespace LinearMatroid.BasisPrice
variable {B J : Type}

/-- A walk from a fixed anchor. A row assigned to b demands a
price increase of cost(b) − cost(a) when going from a to b. -/
inductive Walk {I : Type} (g : I → B) (c : I → B → Int) (root : B) :
    B → Int → Prop
| start : Walk g c root root 0
| step {a w} (p : Walk g c root a w) (i : I) :
    Walk g c root (g i) (w + c i (g i) - c i a)

private theorem top (P : Int → Prop) (m : Int) (bound : ∀ w, P w → w ≤ m)
    (v : Int) (hv : P v) : ∃ w, P w ∧ ∀ z, P z → z ≤ w := by
  classical
  by_cases h : ∃ z, P z ∧ v < z
  · obtain ⟨z,hz,lt⟩ := h
    exact top P m bound z hz
  · exact ⟨v,hv,fun z hz => by
      have : ¬ v < z := fun lt => h ⟨z,hz,lt⟩
      omega⟩
termination_by (m-v).toNat
decreasing_by have := bound z hz; omega

/-- Discrete calibration from the no-profitable-cycle condition.
Use only answers in the support, so every vertex has an assigned row. -/
theorem prices {I : Type} (g : I → B) (c : I → B → Int) (root : B)
    (onto : ∀ b, ∃ i, g i = b)
    (closed : ∀ w, Walk g c root root w → w ≤ 0) :
    ∃ y : B → Int, ∀ i a, c i (g i) - y (g i) ≤ c i a - y a := by
  classical
  obtain ⟨r,hr⟩ := onto root
  have best (b : B) : ∃ w, Walk g c root b w ∧ ∀ z, Walk g c root b z → z ≤ w := by
    obtain ⟨i,rfl⟩ := onto b
    refine top _ (c r (g i) - c r (g r)) ?_ _ (.step .start i)
    intro z hz
    have h := hz.step r
    rw [hr] at h ⊢
    have := closed _ h
    omega
  let y := fun b => Classical.choose (best b)
  have spec (b : B) : Walk g c root b (y b) ∧ ∀ z, Walk g c root b z → z ≤ y b :=
    Classical.choose_spec (best b)
  refine ⟨y, fun i a => ?_⟩
  have := (spec (g i)).2 _ ((spec a).1.step i)
  omega

/-- Any price attaining each supported answer somewhere is Lipschitz
for the largest possible directed raw cost difference. -/
theorem lip (y : B → Rat) (a b : B) (cost : B → Rat) (d : Rat)
    (wins : cost b - y b ≤ cost a - y a)
    (bound : cost a - cost b ≤ d) : y a - y b ≤ d := by grind

/-- Canonical pieces on the support. For bases the distance is the
number of missing members of the centre. -/
theorem envelope (y : B → Rat) (d : B → B → Rat)
    (diag : ∀ a, d a a = 0) (bound : ∀ a b, y a - y b ≤ d a b)
    (b : B) : (∀ a, y a - d a b ≤ y b) ∧ ∃ a, y a - d a b = y b := by
  constructor
  · intro a
    have := bound a b
    grind
  · exact ⟨b, by have := diag b; grind⟩

/-- A compatible answer must pay both the cost of choosing a piece
and its within-piece cycle bound. -/
theorem charge (obj : B → Rat) (dom : J → B → Prop) (piece : J → B → Rat)
    (compatible : B → Prop) (floor bill : J → Rat) (base target : Rat)
    (cover : ∀ b, ∃ j, dom j b ∧ piece j b = obj b)
    (cycles : ∀ j b, dom j b → compatible b → floor j + bill j ≤ piece j b)
    (common : ∀ j, target ≤ floor j - base + bill j)
    (b : B) (ok : compatible b) : target ≤ obj b - base := by
  obtain ⟨j,h,e⟩ := cover b
  have := cycles j b h ok
  have := common j
  grind

end LinearMatroid.BasisPrice
