import LinearMatroid.IdealGap

/-! Redundant quotas of a comparison transcript and the largest relation
that can be imposed on the quota sets. -/
namespace LinearMatroid.EssentialIdeals
open Classical SwapComponents
noncomputable section
variable {α : Type}

def diff (xs : List α) (A B : Mask α) :=
  sizeOfMask (fun y => A y ∧ allItems y ∧ ¬ B y) xs

theorem triangle (xs : List α) (A B C : Mask α) :
    diff xs A C ≤ diff xs A B + diff xs B C := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    simp only [diff,sizeOfMask,tally,allItems] at *
    grind

theorem count (xs : List α) (A B : Mask α) :
    sizeOfMask A xs + diff xs B A = sizeOfMask B xs + diff xs A B := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    simp only [diff,sizeOfMask,tally,allItems] at *
    grind

theorem zeroDiff (xs : List α) (A B : Mask α) (h : diff xs A B = 0) :
    ∀ x ∈ xs, A x → B x := by
  induction xs with
  | nil => simp
  | cons x t ih =>
    simp only [diff,sizeOfMask,tally,allItems,List.mem_cons] at *
    grind

def essential (M : Rank α) (xs : List α) (p : α → α → Prop) (A : Mask α) :=
  ideal p A ∧ ∀ B, ideal p B → M.r A = M.r B + diff xs A B → B = A

def forced (M : Rank α) (xs : List α) (p : α → α → Prop) (x y : α) :=
  ∀ A, essential M xs p A → A y → A x

theorem preorder (M : Rank α) (xs : List α) (p : α → α → Prop) :
    (∀ x y, p x y → forced M xs p x y) ∧
    (∀ x, forced M xs p x x) ∧
    (∀ x y z, forced M xs p x y → forced M xs p y z → forced M xs p x z) :=
  ⟨fun x y e _ h => h.1 x y e, fun _ _ _ => id,
   fun _ _ _ a b A h e => a A h (b A h e)⟩

theorem witness (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (p : α → α → Prop) (A : Mask α) (ha : ideal p A) :
    ∃ B, essential M xs p B ∧ M.r A = M.r B + diff xs A B := by
  by_cases h : essential M xs p A
  · refine ⟨A,h,?_⟩
    have z : diff xs A A = 0 := by
      clear h ha full
      induction xs with
      | nil => rfl
      | cons x t ih =>
        simp only [diff,sizeOfMask,tally] at *
        grind
    omega
  have ex : ∃ B, ideal p B ∧ M.r A = M.r B + diff xs A B ∧ B ≠ A := by
    apply byContradiction
    intro no
    exact h ⟨ha,fun B hb e => byContradiction fun ne => no ⟨B,hb,e,ne⟩⟩
  obtain ⟨B,hb,e,ne⟩ := ex
  obtain ⟨C,hc,g⟩ := witness M xs full p B hb
  have u : M.r A ≤ M.r C + diff xs A C := IdealGap.lip M xs full A C
  have := triangle xs A B C
  exact ⟨C,hc,by omega⟩
termination_by (M.r A, diff xs allItems A)
decreasing_by
  by_cases lt : M.r B < M.r A
  · exact Prod.Lex.left _ _ lt
  have z : diff xs A B = 0 := by omega
  have pos : diff xs B A ≠ 0 := by
    intro v
    exact ne (funext fun x => propext ⟨zeroDiff xs B A v x (full x),
      zeroDiff xs A B z x (full x)⟩)
  have complement (D : Mask α) : sizeOfMask D xs + diff xs allItems D =
      sizeOfMask allItems xs := by
    have := count xs D allItems
    have t : diff xs D allItems = 0 := by
      suffices ∀ ys, diff ys D allItems = 0 from this xs
      intro ys
      induction ys with
      | nil => rfl
      | cons x t ih => simpa [diff,sizeOfMask,tally,allItems] using ih
    omega
  have := count xs A B
  have := complement A
  have := complement B
  have eq : M.r B = M.r A := by omega
  rw [eq]
  exact Prod.Lex.right _ (by omega)

/-- Testing additive error only on the essential ideals is enough. -/
theorem test (M N : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (p : α → α → Prop) (d : Nat) :
    (∀ A, ideal p A → N.r A ≤ M.r A + d) ↔
    (∀ A, essential M xs p A → N.r A ≤ M.r A + d) := by
  refine ⟨fun h A e => h A e.1,fun h A ha => ?_⟩
  obtain ⟨B,hb,e⟩ := witness M xs full p A ha
  have u : N.r A ≤ N.r B + diff xs A B := IdealGap.lip N xs full A B
  have := h B hb
  omega

/-- Rank from just the q-ideal quotas. -/
def envelope (M N : Rank α) (xs : List α) (q : α → α → Prop) :=
  (∀ A B, ideal q B → N.r A ≤ M.r B + diff xs A B) ∧
  (∀ A, ∃ B, ideal q B ∧ N.r A = M.r B + diff xs A B)

theorem existsEnvelope (M : Rank α) (xs : List α) (nd : xs.Nodup)
    (full : ∀ x, x ∈ xs) (q : α → α → Prop) :
    ∃ N, envelope M N xs q := by
  obtain ⟨N,_,_,u,v⟩ := IdealExtension.extend (ideal q) M.r xs allItems nd
    (by unfold ideal; simp) (fun _ _ a b => idealsCup a b)
    (fun _ _ a b => idealsCap a b) M.zero
    (fun A J _ _ => Posterior.rankSubmod M xs full A J)
    (fun A J _ _ => IdealGap.lip M xs full A J)
  exact ⟨N,u,v⟩

theorem maximal (M N : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (p q : α → α → Prop) (inc : ∀ x y, p x y → q x y)
    (env : envelope M N xs q) :
    (∀ A, ideal p A → N.r A = M.r A) ↔
    (∀ x y, q x y → forced M xs p x y) := by
  constructor
  · intro agree x y e A h a
    obtain ⟨B,hb,g⟩ := env.2 A
    have b : ideal p B := fun i j r => hb i j (inc i j r)
    have eq := h.2 B b ((agree A h.1).symm.trans g)
    subst B
    exact hb x y e a
  · intro sub A ha
    obtain ⟨B,hb,e⟩ := witness M xs full p A ha
    have u := env.1 A B (fun i j r => sub i j r B hb)
    obtain ⟨C,_,g⟩ := env.2 A
    have l : M.r A ≤ M.r C + diff xs A C := IdealGap.lip M xs full A C
    omega

end
end LinearMatroid.EssentialIdeals
