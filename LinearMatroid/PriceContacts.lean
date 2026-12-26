import LinearMatroid.SealForest
import LinearMatroid.ProxyBudget

/-! Equality components and the obstruction to assigning one price
per matched pair. See PRICE_CONTACTS.md. -/
namespace LinearMatroid.PriceContacts
variable {α : Type}

/-- Every possible realisation can contribute edges to a common
decoder graph. Even a walk mixing such realisations is monochromatic. -/
def possible (E : List (α × α)) (edge : α → α → Prop) (e : α × α) :=
  ∃ F : List (α × α), e ∈ F ∧ (∀ f ∈ F, edge f.1 f.2) ∧
    (F.map Prod.fst).Perm (E.map Prod.fst) ∧
    (F.map Prod.snd).Perm (E.map Prod.snd)

theorem same (p : α → Nat) (E U : List (α × α)) (edge : α → α → Prop)
    (ordered : ∀ a b, edge a b → p a ≤ p b)
    (tight : ∀ e ∈ E, p e.1 = p e.2)
    (ok : ∀ e ∈ U, possible E edge e)
    {x y : α} (walk : SealForest.Reach U x y) : p x = p y := by
  induction walk with
  | refl => rfl
  | edge h =>
    obtain ⟨F,m,v,l,r⟩ := ok _ h
    exact Seal.noCross p E F tight (fun f hf => ordered _ _ (v f hf)) l r _ m
  | symm _ ih => exact ih.symm
  | trans _ _ l r => exact l.trans r

/-- Feasible contact prices on matched pairs. The preorder may be
the reflexive transitive closure of the exchange arrows on pairs. -/
theorem prices (all : List α) (full : ∀ x, x ∈ all)
    (R : α → α → Prop) (self : ∀ x, R x x)
    (trans : ∀ x y z, R x y → R y z → R x z) (L U : α → Nat) :
    (∃ p : α → Nat, (∀ i, L i ≤ p i ∧ p i ≤ U i) ∧
      ∀ i j, R i j → p i ≤ p j) ↔
    ∀ i j, R i j → L i ≤ U j := by
  classical
  constructor
  · rintro ⟨p,b,h⟩ i j a
    exact Nat.le_trans (b i).1 (Nat.le_trans (h i j a) (b j).2)
  intro paths
  let p := fun j => ((all.filter fun i => decide (R i j)).map L).foldl max 0
  have bound (j : α) (k : Nat) : p j ≤ k ↔ ∀ i, R i j → L i ≤ k := by
    have aux (xs : List Nat) (b : Nat) :
        xs.foldl max b ≤ k ↔ b ≤ k ∧ ∀ a ∈ xs, a ≤ k := by
      induction xs generalizing b with
      | nil => simp
      | cons a xs ih => simp [ih, Nat.max_le, and_assoc]
    simp [p,aux,full]
  have reach (i j : α) (r : R i j) : L i ≤ p j :=
    (bound j (p j)).mp (Nat.le_refl _) i r
  exact ⟨p,fun j => ⟨reach j j (self j),(bound j _).mpr (fun i r => paths i j r)⟩,
    fun i j r => (bound i _).mpr fun x h => reach x j (trans x i j h r)⟩

/-- At most one arrow never obstructs the actual exchange intervals. -/
theorem detour (y x : α → Nat) (edge : α → α → Prop)
    (early : ∀ i j, edge i j → y i < x j)
    (matched : ∀ i, edge i i) (i j : α) (bad : x j < y i) :
    i ≠ j ∧ ¬ edge i j := by
  constructor
  · rintro rfl
    exact Nat.lt_asymm bad (early i i (matched i))
  · exact fun a => Nat.lt_asymm bad (early i j a)

/-- Sharing a split of a rank interval gives feasible monotone prices
when the different splitting intervals are disjoint. -/
theorem barriers (a y p x b : α → Nat)
    (inside : ∀ i, a i ≤ y i ∧ y i ≤ p i ∧ p i ≤ x i ∧ x i ≤ b i)
    (sep : ∀ i j, p j < p i → b j < a i)
    (i j : α) (h : y i < x j) : p i ≤ p j := by
  have := inside i
  have := inside j
  by_cases rev : p j < p i
  · have := sep i j rev
    omega
  omega

end LinearMatroid.PriceContacts
