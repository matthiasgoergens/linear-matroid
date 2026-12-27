import LinearMatroid.LocalOrder

/-! Charge all simultaneous leave-one-out errors of a slot forecast
to one greedy scan. Lists put cheaper items in the tail. -/
namespace LinearMatroid.ReverseForecast
open Classical LocalOrder
noncomputable section
variable {α : Type}

def off (S T : Mask α) : Mask α := fun x => S x ∧ ¬ T x

def err (S : Mask α) (f : α → List α → Prop) :=
  tally (fun x t => ¬ (S x ↔ f x t))

/-- Freezing the outside bits at the target mask cannot increase
Hamming error. No independence assumption on the target mask. -/
theorem freeze (M : Rank α) (S T : Mask α) (xs : List α) (full : ∀ x, x ∈ xs) :
    tally (fun x t => T x ∧ ¬ (S x ↔ pick M (off S T) T x t)) xs ≤
      err S (takeItem M allItems) xs := by
  let C := off S T
  let A : Mask α := fun x => T x ∨ C x
  let f := pick M C T
  let g := takeItem M A
  let h := takeItem M allItems
  have fg (x : α) (t : List α) (p : f x t) : g x t := by
    refine ⟨Or.inl p.1,Rank.smaller ?_ p.2⟩
    rintro i ⟨m,a|a⟩
    · exact .inr ⟨m,a⟩
    · exact .inl a
  have loss : tally (fun x t => T x ∧ ¬ (S x ↔ f x t)) xs + tally f xs + tally (takeItem M C) xs ≤
      err S g xs + tally g xs := by
    clear full
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have := fg x t
      have : g x t → T x ∨ C x := fun p => p.1
      have : f x t → T x := fun p => p.1
      have : takeItem M C x t → C x := fun p => p.1
      have : C x ↔ S x ∧ ¬ T x := Iff.rfl
      simp only [err,tally] at *
      grind
  have del : err S g xs + tally h xs ≤ err S h xs + tally g xs := by
    clear loss
    clear full
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have : h x t → A x → g x t := fun p m => restrict_take (fun _ _ => trivial) m p
      have : g x t → A x := fun p => p.1
      have : S x → h x t → g x t := fun s => restrict_take (fun _ _ => trivial)
        (show A x by unfold A C off; grind)
      simp only [err,tally] at *
      grind
  -- On a full list the ranks pay the differences in the two scans.
  have rank (B : Mask α) : tally (takeItem M B) xs = M.r B := by
    rw [greedy_rank,show seen B xs = B by funext x; simp [seen,full]]
  have rc := total M C T xs
  rw [show pool C T xs = A by funext i; simp [pool,seen,A,full,or_comm]] at rc
  have top := total M A allItems xs
  rw [show pool A allItems xs = allItems by funext i; simp [pool,seen,allItems,full]] at top
  have rg : tally g xs = M.r A := rank A
  have rh : tally h xs = M.r allItems := rank allItems
  have rf : M.r C + tally f xs = M.r A := rc
  rw [rank C] at loss
  change tally (fun x t => T x ∧ ¬ (S x ↔ f x t)) xs ≤ err S h xs
  omega

/-- Only the unexposed sample is needed to make the prediction.
x's own position is never used in the rank test. -/
def context (S T : Mask α) (b : α → Nat) (x : α) (j : Nat) : Mask α :=
  fun y => off S T y ∨ (T y ∧ y ≠ x ∧ b y ≤ j)

def up (M : Rank α) (x : α) (A : Mask α) := M.r A < M.r (add x A)

def charged (M : Rank α) (S T : Mask α) (b : α → Nat) (x : α) :=
  T x ∧ ((¬ S x ∧ up M x (context S T b x (b x))) ∨
         (S x ∧ ¬ up M x (fun y => off S T y ∨ (T y ∧ b y < b x))))

/-- List the buckets in order with sampled labels first inside each.
The two hypotheses state exactly the predecessor inclusions needed.
The bound is the distance of this scan's basis to the sample. -/
theorem simultaneous (M : Rank α) (S T : Mask α) (b : α → Nat)
    (xs : List α) (full : ∀ x, x ∈ xs)
    (within : ∀ x t, (∃ s, xs = s ++ x::t) → ∀ y ∈ t, y ≠ x ∧ b y ≤ b x)
    (earlier : ∀ x t, (∃ s, xs = s ++ x::t) → ∀ y, b y < b x → y ∈ t) :
    sizeOfMask (charged M S T b) xs ≤ err S (takeItem M allItems) xs := by
  apply Nat.le_trans _ (freeze M S T xs full)
  suffices ∀ l : List α, (∃ s, xs = s ++ l) →
      sizeOfMask (charged M S T b) l ≤
      tally (fun x t => T x ∧ ¬ (S x ↔ pick M (off S T) T x t)) l from this xs ⟨[],rfl⟩
  intro l
  induction l with
  | nil => intro; exact Nat.le_refl _
  | cons x t ih =>
    rintro ⟨s,e⟩
    specialize ih ⟨s++[x], by simp [e]⟩
    have imp : charged M S T b x → T x ∧ ¬ (S x ↔ pick M (off S T) T x t) := by
      rintro ⟨tx,h⟩
      refine ⟨tx,fun eq => ?_⟩
      rcases h with ⟨no,win⟩|⟨yes,lose⟩
      · apply no
        apply eq.mpr
        refine ⟨tx,Rank.smaller ?_ win⟩
        rintro y (a|⟨m,a⟩)
        · exact .inl a
        exact .inr ⟨a,within x t ⟨s,e⟩ y m⟩
      · apply lose
        apply Rank.smaller _ (eq.mp yes).2
        rintro y (a|⟨a,h⟩)
        · exact .inl a
        exact .inr ⟨earlier x t ⟨s,e⟩ y h,a⟩
    simp only [sizeOfMask,tally] at *
    grind

end

/-- For t = 1,...,n the number of suffix bits required at a level
with mean deficit H is at most 4H. Here H is scaled by a denominator. -/
theorem suffix (n num den : Nat) (pos : 0 < den) :
    den * ((List.range n).filter (fun i => decide ((i+1)*den < 4*num))).length ≤ 4*num := by
  let a := (List.range n).filter (fun i => decide ((i+1)*den < 4*num))
  have sub : a ⊆ List.range (4*num / den) := by
    intro i hi
    have h := of_decide_eq_true (List.mem_filter.mp hi).2
    exact List.mem_range.mpr ((Nat.le_div_iff_mul_le pos).mpr (Nat.le_of_lt h))
  have nd : a.Nodup := List.nodup_range.filter _
  have le := nd.length_le_of_subset sub
  rw [List.length_range] at le
  rw [Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le pos).mp le

end LinearMatroid.ReverseForecast
