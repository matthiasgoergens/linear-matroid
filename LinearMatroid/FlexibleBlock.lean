import LinearMatroid.LocalOrder

/-! One block with an arbitrary exterior contraction, after any globally sound
fixings inside the block. The free and contracted masks may overlap. -/
namespace LinearMatroid.FlexibleBlock
open Classical LocalOrder
noncomputable section
variable {α : Type}

def At (xs : List α) (x : α) (t : List α) := ∃ a, xs = a ++ x::t

theorem trim (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs) (C A : Mask α)
    (safe : ∀ x t, At xs x t → pick M C allItems x t → A x) :
    ∀ x t, At xs x t → (pick M C allItems x t ↔ pick M C A x t) := by
  apply exact_at
  · intro x t h win
    exact ⟨safe x t h win, Rank.smaller (fun _ e => e.imp_right
      (fun a => ⟨a.1,trivial⟩)) win.2⟩
  have l := total M C allItems xs
  have r := total M C A xs
  have k := total M (pool C A xs) allItems xs
  have eq (D : Mask α) : pool D allItems xs = allItems := by
    funext x; simp [pool,seen,allItems,full]
  rw [eq] at l k
  omega

def both (C W : Mask α) : Mask α := fun y => C y ∨ W y

theorem under (M : Rank α) (C W : Mask α) (x : α) (t : List α)
    (h : pick M (both C W) allItems x t) :
    takeItem M allItems x t ∧ ¬C x ∧ ¬W x := by
  have a : ¬both C W x := by
    intro e
    have eq : add x (pool (both C W) allItems t) = pool (both C W) allItems t := by
      funext y; simp only [add,pool]; grind
    exact Nat.lt_irrefl _ (by simpa only [eq] using h.2)
  exact ⟨⟨trivial, Rank.smaller (fun _ e => Or.inr e) h.2⟩,
    fun c => a (Or.inl c),fun w => a (Or.inr w)⟩

/-- U is the block, C the contracted outside rows, T the cross-only test
set and L its list of winning external challengers. W and Z are previously
certified internal winners and losers. -/
def retained (U W Z L : Mask α) : Mask α :=
  fun x => (U x ∧ ¬W x ∧ ¬Z x) ∨ (¬U x ∧ L x)

theorem restrictBlock (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (U C T L W Z : Mask α)
    (ext : ∀ x, ¬U x → ¬C x → T x)
    (list : ∀ x t, At xs x t → ¬U x → pick M C T x t → L x)
    (loser : ∀ x t, At xs x t → Z x → ¬takeItem M allItems x t) :
    ∀ x t, At xs x t → (pick M (both C W) allItems x t ↔
      pick M (both C W) (retained U W Z L) x t) := by
  apply trim M xs full
  intro x t a h
  obtain ⟨g,c,w⟩ := under M C W x t h
  by_cases i : U x
  · exact .inl ⟨i,w,fun z => loser x t a z g⟩
  refine .inr ⟨i,list x t a i ⟨ext x i c,Rank.smaller ?_ h.2⟩⟩
  intro y hy
  exact hy.imp (fun v => Or.inl v) (fun v => ⟨v.1,trivial⟩)

theorem rankBudget (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (C W : Mask α) : M.r (both C W) ≤ M.r C + sizeOfMask W xs := by
  have e := total M C W xs
  rw [show pool C W xs = both C W by funext x; simp [pool,both,seen,full]] at e
  have a (ys : List α) : tally (pick M C W) ys ≤ sizeOfMask W ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons y t ih =>
      have h : pick M C W y t → W y := And.left
      unfold sizeOfMask at *
      simp only [tally]
      grind
  have := a xs
  omega

def cert (M : Rank α) (C U W Z L : Mask α) (x : α) (t : List α) :=
  W x ∨ (U x ∧ pick M (both C W) (retained U W Z L) x t)

theorem certified (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (U C T L W Z : Mask α)
    (ext : ∀ x, ¬U x → ¬C x → T x)
    (list : ∀ x t, At xs x t → ¬U x → pick M C T x t → L x)
    (winner : ∀ x t, At xs x t → W x → U x ∧ takeItem M allItems x t)
    (loser : ∀ x t, At xs x t → Z x → ¬takeItem M allItems x t) :
    (∀ x t, At xs x t → cert M C U W Z L x t → U x ∧ takeItem M allItems x t) ∧
    M.r allItems ≤ M.r C + tally (cert M C U W Z L) xs + sizeOfMask L xs := by
  have eq := restrictBlock M xs full U C T L W Z ext list loser
  constructor
  · intro x t a h
    rcases h with w|⟨i,h⟩
    · exact winner x t a w
    exact ⟨i,(under M C W x t ((eq x t a).mpr h)).1⟩
  have e := total M (both C W) allItems xs
  rw [show pool (both C W) allItems xs = allItems by
    funext x; simp [pool,seen,allItems,full]] at e
  have a (ys : List α) (part : ∃ l, xs = l ++ ys) :
      sizeOfMask W ys + tally (pick M (both C W) allItems) ys ≤
      tally (cert M C U W Z L) ys + sizeOfMask L ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      obtain ⟨l,r⟩ := part
      specialize ih ⟨l ++ [x],by simp [r]⟩
      have he := eq x t ⟨l,r⟩
      have w := under M C W x t
      have f : pick M (both C W) (retained U W Z L) x t → U x ∨ L x :=
        fun h => h.1.imp And.left And.right
      unfold sizeOfMask at *
      simp only [tally,cert] at *
      grind
  have := a xs ⟨[],rfl⟩
  have := rankBudget M xs full C W
  omega

theorem gap (n r u c d w z s t : Nat)
    (rank : r ≤ n) (exterior : c+d ≤ n-u) (small : u ≤ n)
    (lower : r ≤ c+w+s) (upper : n-r ≤ d+z+t) :
    u ≤ w+z+s+t := by omega

end
end LinearMatroid.FlexibleBlock
