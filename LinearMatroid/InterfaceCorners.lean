import LinearMatroid.Freeze

/-! Certified local winners using the largest possible exterior.
Lists are expensive first. The context includes earlier local labels. -/
namespace LinearMatroid.InterfaceCorners
open Classical LocalOrder
noncomputable section
variable {α β : Type}

/-- A crossing implication between visible bits factors through a boundary bit.
Use the least joint optimum containing the source, and greatest avoiding
the target. Meet and glue would otherwise violate the implication. -/
theorem factor (ok : Mask α → Prop) (port : β → α) (x y : α)
    (lo hi : Mask α) (l : ok lo) (h : ok hi) (lx : lo x) (hy : ¬hi y)
    (least : ∀ z, ok z → z x → Sub lo z)
    (greatest : ∀ z, ok z → ¬z y → Sub z hi)
    (meet : ∀ u v, ok u → ok v → ok (fun i => u i ∧ v i))
    (glue : ∀ u v, ok u → ok v → (∀ b, u (port b) ↔ v (port b)) →
      u x → ¬v y → ∃ z, ok z ∧ z x ∧ ¬z y)
    (implies : ∀ z, ok z → z x → z y) :
    ∃ b, (∀ z, ok z → z x → z (port b)) ∧ (∀ z, ok z → z (port b) → z y) := by
  have diff : ∃ b, lo (port b) ∧ ¬hi (port b) := by
    apply byContradiction
    intro no
    have eq : ∀ b, lo (port b) ↔ (lo (port b) ∧ hi (port b)) := by
      intro b
      exact ⟨fun a => ⟨a,byContradiction fun c => no ⟨b,a,c⟩⟩,And.left⟩
    obtain ⟨z,hz,hx,ny⟩ := glue lo _ l (meet lo hi l h) eq lx (fun a => hy a.2)
    exact ny (implies z hz hx)
  obtain ⟨b,a,c⟩ := diff
  exact ⟨b,fun z hz hx => least z hz hx _ a,
    fun z hz hb => byContradiction fun ny => c (greatest z hz ny _ hb)⟩

/-- All actual predecessors lie in the enlarged context. -/
theorem safe (M : Rank α) (H S real : Mask α) (x : α) (t : List α)
    (high : Sub real (pool H S t)) (a : pick M H S x t) :
    M.r real < M.r (add x real) := Rank.smaller high a.2

/-- A block A, earlier local prefix P, and next segment S.
An outside label is blocked if it still needs a local prerequisite. -/
def blocked (edge : α → α → Prop) (A P : Mask α) (y : α) :=
  ∃ w, A w ∧ ¬P w ∧ edge w y

def context (edge : α → α → Prop) (A P : Mask α) : Mask α :=
  fun y => P y ∨ (¬A y ∧ ¬blocked edge A P y)

def closed (edge : α → α → Prop) (U : Mask α) :=
  ∀ w y, edge w y → U y → U w

/-- Both local prefixes extend to tight sets using the same exterior. -/
theorem endpoints (edge : α → α → Prop) (A P S : Mask α)
    (source : ∀ w y z, edge w y → ¬edge z w)
    (before : ∀ w y, edge w y → A w → P y → P w)
    (through : ∀ w y, edge w y → A w → S y → P w ∨ S w) :
    closed edge (context edge A P) ∧
    closed edge (Freeze.join (context edge A P) S) := by
  have outside (w y : α) (e : edge w y) (a : ¬A w) :
      context edge A P w := by
    refine Or.inr ⟨a,?_⟩
    rintro ⟨z,_,_,f⟩
    exact source w y z e f
  have first : closed edge (context edge A P) := by
    intro w y e hy
    by_cases a : A w
    · left
      rcases hy with p | ⟨_,b⟩
      · exact before w y e a p
      · exact byContradiction fun n => b ⟨w,a,n,e⟩
    exact outside w y e a
  refine ⟨first,?_⟩
  intro w y e hy
  rcases hy with c | s
  · exact Or.inl (first w y e c)
  by_cases a : A w
  · exact Or.imp Or.inl id (through w y e a s)
  exact Or.inl (outside w y e a)

/-- The blocked union stays unchanged before each member of the segment.
It may shrink immediately after its last member. -/
theorem certify (M : Rank α) (edge : α → α → Prop) (A P S : Mask α)
    (cost : α → Nat) (x : α) (t : List α)
    (cheap : ∀ w y, edge w y → cost w < cost y)
    (localEarlier : ∀ w, A w → cost w < cost x → P w ∨ seen S t w)
    (unchanged : ∀ y, blocked edge A P y →
      blocked edge A (fun w => cost w < cost x) y)
    (win : pick M (context edge A P) S x t) :
    let R : Mask α := fun w => cost w < cost x
    M.r R < M.r (add x R) := by
  apply safe M _ _ _ x t _ win
  intro y hy
  change cost y < cost x at hy
  by_cases a : A y
  · exact Or.imp Or.inl id (localEarlier y a hy)
  refine Or.inl (Or.inr ⟨a,?_⟩)
  intro b
  obtain ⟨w,_,later,e⟩ := unchanged y b
  exact later (Nat.lt_trans (cheap w y e) hy)

/-- At the two tight endpoints the change in rank discrepancy is at most d. -/
theorem count (M J : Rank α) (H S : Mask α) (xs : List α)
    (k d : Nat) (tight : J.r (pool H S xs) = J.r H + k)
    (osc : M.r H + J.r (pool H S xs) ≤ M.r (pool H S xs) + J.r H + d) :
    k ≤ tally (pick M H S) xs + d := by
  have := LocalOrder.total M H S xs
  omega

theorem segment (M J : Rank α) (edge : α → α → Prop) (A P S G : Mask α)
    (labels xs : List α) (d : Nat)
    (cover : ∀ x, S x → x ∈ xs)
    (inside : Sub S A) (apart : ∀ x, S x → ¬P x)
    (source : ∀ w y z, edge w y → ¬edge z w)
    (before : ∀ w y, edge w y → A w → P y → P w)
    (through : ∀ w y, edge w y → A w → S y → P w ∨ S w)
    (tight : ∀ U, closed edge U → J.r U = sizeOfMask (fun x => U x ∧ G x) labels)
    (osc : ∀ U V, M.r U + J.r V ≤ M.r V + J.r U + d) :
    sizeOfMask (fun x => S x ∧ G x) labels ≤
      tally (pick M (context edge A P) S) xs + d := by
  let H := context edge A P
  have eq : pool H S xs = Freeze.join H S := by
    funext x
    exact propext (or_congr Iff.rfl ⟨And.right,fun a => ⟨cover x a,a⟩⟩)
  obtain ⟨u,v⟩ := endpoints edge A P S source before through
  apply count M J H S xs _ d _ (osc _ _)
  rw [eq,tight _ v,tight _ u]
  have dis (x : α) (s : S x) : ¬H x := by
    rintro (p | h)
    · exact apart x s p
    · exact h.1 (inside x s)
  change sizeOfMask (fun x => (H x ∨ S x) ∧ G x) labels =
    sizeOfMask (fun x => H x ∧ G x) labels + sizeOfMask (fun x => S x ∧ G x) labels
  clear tight
  induction labels with
  | nil => simp [sizeOfMask,tally]
  | cons x l ih =>
    simp only [sizeOfMask,tally] at ih ⊢
    by_cases a : S x
    · simp only [a,dis x a] at *
      split <;> split <;> split <;> grind
    · simp only [a] at *
      split <;> split <;> split <;> grind

theorem budget (n m r q marks d s : Nat)
    (orientation : n ≤ 2*r) (diff : r ≤ q+d)
    (bill : q ≤ marks+s*d) (small : 4*((s+1)*d) ≤ n)
    (remaining : m + marks = n) : 4*m ≤ 3*n := by
  rw [Nat.add_mul, Nat.one_mul] at small
  omega

end
end LinearMatroid.InterfaceCorners
