import LinearMatroid.SwapQueries

/-! The finest partition allowing local greedy decisions. -/
namespace LinearMatroid.SwapComponents
open Classical
noncomputable section
variable {α β : Type} {p : α → α → Prop} {M : Rank α}

def factors (M : Rank α) (p : α → α → Prop) (colour : α → β) :=
  ∀ i, ∃ N : Rank α, (∀ A, N.r A = N.r (cap A (fun z => colour z = i))) ∧
    ∀ w, valid p w → ∀ x, colour x = i → (win N w x ↔ win M w x)

def internal (M : Rank α) (p : α → α → Prop) (colour : α → β) :=
  ∀ x u v, valid p u → valid p v →
    (∀ a b, colour a = colour x → colour b = colour x → (u a < u b ↔ v a < v b)) →
    (win M u x ↔ win M v x)

def respects (M : Rank α) (p : α → α → Prop) (colour : α → β) :=
  ∀ x y, edge M p x y → colour x = colour y

theorem realise (xs : List α) (ord : order p xs) (nd : xs.Nodup)
    (full : ∀ x, x ∈ xs) (irr : ∀ x, ¬ p x x)
    {colour : α → β} (h : respects M p colour) : factors M p colour := by
  intro i
  have hc : closed M p (fun z => colour z = i) := fun x y e => by simp [h x y e]
  obtain ⟨N,supp,localStep,_⟩ := decompose hc irr xs ord nd full
  refine ⟨N,supp,?_⟩
  intro w hw x hx
  let A := fun z => w z < w x
  have ai : ideal p A := fun a b e t => Nat.lt_trans (hw.2 a b e) t
  have av : avail p A x := ⟨Nat.lt_irrefl _,fun a h => hw.2 a x h⟩
  have eq : cap (add x A) (fun z => colour z = i) = add x (cap A (fun z => colour z = i)) := by
    funext z; unfold cap add; grind
  change N.r A < N.r (add x A) ↔ _
  rw [supp A,supp (add x A),eq]
  exact localStep A ai x av hx

theorem onlyInside {colour : α → β} (h : factors M p colour) :
    internal M p colour := by
  intro x u v hu hv same
  obtain ⟨N,supp,agree⟩ := h (colour x)
  rw [← agree u hu x rfl,← agree v hv x rfl]
  let C := fun z => colour z = colour x
  have eq : cap (fun z => u z < u x) C = cap (fun z => v z < v x) C := by
    funext z; unfold cap C; grind
  have eq' : cap (add x (fun z => u z < u x)) C = cap (add x (fun z => v z < v x)) C := by
    funext z; unfold cap C add; grind
  unfold win
  dsimp only
  rw [supp (fun z => u z < u x),supp (add x (fun z => u z < u x)),eq,eq',
    ← supp,← supp]

theorem cannotSplit {w : α → Nat} {n : Nat} (hw : valid p w) (bound : ∀ x, w x < n)
    {colour : α → β} (h : internal M p colour) : respects M p colour := by
  intro x y e
  obtain ⟨u,v,a,b,c,d,same⟩ := necessary hw bound e
  apply Classical.byContradiction
  intro ne
  exact d ((h x u v a b (fun i j hi hj => same i j (by grind))).mp c)

theorem factor_iff (xs : List α) (ord : order p xs) (nd : xs.Nodup)
    (full : ∀ x, x ∈ xs) {w : α → Nat} {n : Nat}
    (hw : valid p w) (bound : ∀ x, w x < n) (colour : α → β) :
    factors M p colour ↔ respects M p colour :=
  ⟨fun h => cannotSplit hw bound (onlyInside h),
   realise xs ord nd full (fun x h => Nat.lt_irrefl _ (hw.2 x x h))⟩

inductive Linked (M : Rank α) (p : α → α → Prop) : α → α → Prop
  | refl (x) : Linked M p x x
  | pair {x y} : edge M p x y → Linked M p x y
  | symm {x y} : Linked M p x y → Linked M p y x
  | trans {x y z} : Linked M p x y → Linked M p y z → Linked M p x z

theorem finest (xs : List α) (ord : order p xs) (nd : xs.Nodup)
    (full : ∀ x, x ∈ xs) {w : α → Nat} {n : Nat}
    (hw : valid p w) (bound : ∀ x, w x < n) :
    factors M p (Linked M p) ∧
    ∀ colour : α → β, internal M p colour →
      ∀ x y, Linked M p x y → colour x = colour y := by
  constructor
  · apply (factor_iff xs ord nd full hw bound _).mpr
    intro x y e
    funext z
    exact propext ⟨fun h => (Linked.pair e).symm.trans h, fun h => (Linked.pair e).trans h⟩
  · intro colour h x y l
    induction l with
    | refl => rfl
    | pair e => exact cannotSplit hw bound h _ _ e
    | symm _ ih => exact ih.symm
    | trans _ _ a b => exact a.trans b

end
end LinearMatroid.SwapComponents
