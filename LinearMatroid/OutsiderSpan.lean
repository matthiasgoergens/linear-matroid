import LinearMatroid.RankBand

/-! A capped comparison span preserves the option to keep outsiders.
The cost units below are twice rank and one per retained label. -/
namespace LinearMatroid.OutsiderSpan
open Classical Freeze LocalOrder
noncomputable section
variable {α : Type}

def diff (A B : Mask α) : Mask α := fun x => A x ∧ ¬ B x
def meet (A B : Mask α) : Mask α := fun x => A x ∧ B x

def bill (M : Rank α) (xs : List α) (A T : Mask α) :=
  2*M.r T + sizeOfMask (diff A T) xs

theorem fewer (xs : List α) {A B : Mask α} (h : Sub A B) :
    sizeOfMask A xs ≤ sizeOfMask B xs := by
  unfold sizeOfMask
  induction xs with
  | nil => simp [tally]
  | cons x t ih =>
    simp only [tally]
    have := h x
    split <;> split <;> grind

/-- A minimiser on the whole active set restricts to a minimiser
on the report, without losing rank. -/
theorem restrictMin (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (H X T : Mask α) (sub : Sub H X)
    (span : ∀ V, Sub V H → bill M xs X T ≤ bill M xs H V) :
    M.r (meet H T) = M.r T ∧
    ∀ V, Sub V H → bill M xs H (meet H T) ≤ bill M xs H V := by
  have h := RankBand.mono M xs full (show Sub (meet H T) T from fun _ e => e.2)
  have k := fewer xs (show Sub (diff H (meet H T)) (diff X T) from
    fun x a => ⟨sub x a.1, fun t => a.2 ⟨a.1,t⟩⟩)
  have z := span (meet H T) (fun _ e => e.1)
  unfold bill at *
  constructor
  · omega
  intro V v
  have := span V v
  omega

/-- All unreported labels lie in the closure of the greatest
minimiser on the report. -/
theorem covers (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (H X T Z : Mask α) (sub : Sub H X)
    (span : ∀ V, Sub V H → bill M xs X T ≤ bill M xs H V)
    (greatest : ∀ U, Sub U H →
      (∀ V, Sub V H → bill M xs H U ≤ bill M xs H V) → Sub U Z) :
    M.r (join Z (diff X H)) = M.r Z := by
  obtain ⟨eq, opt⟩ := restrictMin M xs full H X T sub span
  have ext : Sub (meet H T) Z := greatest _ (fun _ e => e.1) opt
  have all : Sub (diff X H) T := by
    intro x p
    apply Classical.byContradiction
    intro out
    have strict : sizeOfMask (diff H (meet H T)) xs < sizeOfMask (diff X T) xs := by
      have hx := full x
      clear full
      have le : Sub (diff H (meet H T)) (diff X T) :=
        fun y a => ⟨sub y a.1, fun t => a.2 ⟨a.1,t⟩⟩
      clear span greatest eq opt
      unfold sizeOfMask
      induction xs with
      | nil => simp at hx
      | cons y ys ih =>
        simp only [tally]
        have := fewer ys le
        unfold sizeOfMask at this
        have := le y
        simp only [List.mem_cons] at hx
        split <;> split <;> unfold diff meet at * <;> grind
    have := span (meet H T) (fun _ e => e.1)
    unfold bill at this
    omega
  have := dr M xs full ext (diff X H)
  have := RankBand.mono M xs full
    (show Sub (join (meet H T) (diff X H)) T from
      fun y a => a.elim And.right (all y))
  have := RankBand.mono M xs full
    (show Sub Z (join Z (diff X H)) from fun _ e => Or.inl e)
  omega

/-- Moving the public core to the contracted side is affordable
under every extra contraction C, even if some outsiders are
unavailable for retention. -/
theorem moveCore (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (Z H X T C : Mask α) (sub : Sub H X) (core : Sub Z H)
    (opt : ∀ V, Sub V H → bill M xs H Z ≤ bill M xs H V) :
    2*M.r (join (join C T) Z) + sizeOfMask (diff X (join T Z)) xs ≤
    2*M.r (join C T) + sizeOfMask (diff X T) xs := by
  have h := opt (meet Z T) (fun x p => core x p.1)
  have i := dr M xs full
    (show Sub (meet Z T) (join C T) from fun _ e => Or.inr e.2) Z
  have eq : join (meet Z T) Z = Z := by
    funext x
    unfold join meet
    grind
  rw [eq] at i
  have card : sizeOfMask (diff H (meet Z T)) xs + sizeOfMask (diff X (join T Z)) xs =
      sizeOfMask (diff H Z) xs + sizeOfMask (diff X T) xs := by
    clear h i full opt
    unfold sizeOfMask
    induction xs with
    | nil => simp [tally]
    | cons x t ih =>
      have := core x
      have := sub x
      simp only [tally]
      unfold diff meet join at *
      grind
  unfold bill at h
  omega

/-- Verification of lifting from a local minor with a span of
the actual earlier context. -/
theorem lift (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (P D : Mask α) (x : α) (cov : M.r (join D P) = M.r D)
    (win : M.r D < M.r (add x D)) : M.r P < M.r (add x P) := by
  have e := RowProbes.spanTest M xs full
    (show Sub D (join D P) from fun _ a => Or.inl a) cov.symm x
  exact Rank.smaller (show Sub P (join D P) from fun _ a => Or.inr a) (e.mp win)

end
end LinearMatroid.OutsiderSpan

namespace LinearMatroid.OutsiderSpan
open Classical Freeze LocalOrder
noncomputable section
variable {α : Type}

/-- An omitted column with an explanation in forced rows and
rows cheaper than that column cannot invalidate a later local win. -/
theorem skipColumn (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (D A : Mask α) (x y : α) (sub : Sub A D)
    (spanned : M.r (add x A) = M.r A)
    (win : M.r D < M.r (add y D)) :
    M.r (add x D) < M.r (add y (add x D)) := by
  have := M.diminish x A D sub
  have := M.step x D
  exact (RowProbes.spanTest M xs full
    (show Sub D (add x D) from fun _ h => Or.inr h) (by omega) y).mp win

/-- Add a known set of threats only after the row choice. The
same comparison report still spans. Works for capped ranks with
non-unit increments, using just the two set inequalities. -/
theorem extendReport (f : Mask α → Nat)
    (mono : ∀ A B, Sub A B → f A ≤ f B)
    (dr : ∀ A B U, Sub A B → f (join B U) + f A ≤ f (join A U) + f B)
    (H X K : Mask α) (sub : Sub H X) (eq : f H = f X) :
    f (join H K) = f (join X K) := by
  have := dr H X K sub
  have := mono (join H K) (join X K) (fun x h => Or.imp_left (sub x) h)
  omega

end
end LinearMatroid.OutsiderSpan
