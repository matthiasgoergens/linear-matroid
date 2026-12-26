import LinearMatroid.ClosureSpan
import LinearMatroid.ShiftPairs

/-! Greedy certificates for adjacent pairs under arbitrary closure rules. -/
namespace LinearMatroid.ShiftHeight
open Classical ClosureSpan ShiftPairs
noncomputable section
variable {α ι W : Type}

def scan (cl : Mask α → Mask α) (B : Mask α) (e : ι → α) : List ι → List ι
  | [] => []
  | i :: t =>
    let s := scan cl B e t
    if cl (fun x => B x ∨ x ∈ s.map e) (e i) then s else i :: s

variable (cl : Mask α → Mask α) (B : Mask α)

theorem legal (e : ι → α) (t : List ι) :
    Legal cl B ((scan cl B e t).map e) := by
  induction t with
  | nil => trivial
  | cons i t ih =>
    simp only [scan]
    split
    · exact ih
    · rename_i h
      exact ⟨h,ih⟩

theorem covers (mono : ∀ A D, Sub A D → Sub (cl A) (cl D))
    (ext : ∀ A, Sub A (cl A)) (e : ι → α) (t : List ι) :
    ∀ i ∈ t, cl (fun x => B x ∨ x ∈ (scan cl B e t).map e) (e i) := by
  induction t with
  | nil => simp
  | cons i t ih =>
    intro j m
    simp only [scan]
    split
    · rename_i h
      rcases List.mem_cons.mp m with rfl | u
      · exact h
      · exact ih j u
    · rcases List.mem_cons.mp m with rfl | u
      · exact ext _ _ (.inr (by simp))
      · apply mono _ _ _ _ (ih j u)
        intro x hx
        exact hx.imp_right (fun m => List.mem_cons.mpr (.inr m))

theorem replay (e f : ι → α) (i : ι) (same : ∀ j, j ≠ i → e j = f j)
    (t : List ι) (a : i ∉ scan cl B e t) (b : i ∉ scan cl B f t) :
    (scan cl B e t).map e = (scan cl B f t).map f := by
  induction t with
  | nil => rfl
  | cons j t ih =>
    have sub (g : ι → α) (h : i ∉ scan cl B g (j::t)) : i ∉ scan cl B g t := by
      simp only [scan] at h
      split at h
      · exact h
      · exact fun m => h (List.mem_cons.mpr (.inr m))
    specialize ih (sub e a) (sub f b)
    simp only [scan] at a b ⊢
    by_cases eq : j = i
    · subst j
      split at a <;> rename_i h
      · rw [ite_eq_left h]
        split at b <;> rename_i k
        · rw [ite_eq_left k]; exact ih
        · simp at b
      · simp at a
    · simp only [same j eq,ih]
      split
      · exact ih
      · simp [same j eq,ih]

def paid (t : List ι) (i : ι) : Nat := if i ∈ t then 1 else 0

theorem pair (b : Bool) (g h : Bool × Bool) (s t : List ι) (i : ι)
    (agree : i ∉ s → i ∉ t → g = h) :
    2 ≤ loss b g + loss (!b) h + 2 * (paid s i + paid t i) := by
  by_cases a : i ∈ s
  · simp [paid,a]; omega
  by_cases c : i ∈ t
  · simp [paid,c]; omega
  rw [agree a c,flipLoss]
  omega

private theorem permSum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ a b => exact a.trans b

theorem bill (ws : List W) (flip : W → W) (perm : (ws.map flip).Perm ws)
    (bit : W → Bool) (change : ∀ w, bit (flip w) = !bit w)
    (guess : W → Bool × Bool) (kept : W → List ι) (i : ι)
    (agree : ∀ w, i ∉ kept w → i ∉ kept (flip w) → guess w = guess (flip w)) :
    ws.length ≤ (ws.map fun w => loss (bit w) (guess w) + 2 * paid (kept w) i).sum := by
  let cost := fun w => loss (bit w) (guess w) + 2 * paid (kept w) i
  have both (l : List W) : 2*l.length ≤ (l.map cost).sum + ((l.map flip).map cost).sum := by
    induction l with
    | nil => simp
    | cons w l ih =>
      have := pair (bit w) (guess w) (guess (flip w)) _ _ i (agree w)
      simp only [List.length_cons,List.map_cons,List.sum_cons,cost,change] at *
      omega
  have h := both ws
  rw [permSum (perm.map cost)] at h
  change ws.length ≤ (ws.map cost).sum
  omega

/-- For each colour, test its subsequence even after granting all true cells
of the other colours. Scans are represented in reverse chronological order. -/
def fibre (colour : α → ι) (i : ι) (t : List α) : List α :=
  t.filter fun x => decide (colour x = i)

theorem interleave (mono : ∀ A D, Sub A D → Sub (cl A) (cl D))
    (colour : α → ι) (context : ι → Mask α) (t : List α)
    (grant : ∀ x ∈ t, ∀ i, colour x ≠ i → context i x)
    (localRuns : ∀ i, Legal cl (context i) (fibre colour i t)) :
    Legal cl (fun _ => False) t := by
  induction t with
  | nil => trivial
  | cons x xs ih =>
    have h := localRuns (colour x)
    simp only [fibre,List.filter_cons,decide_true,ite_true,Legal] at h
    rw [Legal]
    constructor
    · intro m
      apply h.1
      apply mono _ _ _ _ m
      intro y hy
      have p := hy.resolve_left id
      by_cases e : colour y = colour x
      · exact .inr (List.mem_filter.mpr ⟨p,by simp [e]⟩)
      · exact .inl (grant y (by simp [p]) _ e)
    · apply ih (fun y p => grant y (by simp [p]))
      intro i
      by_cases e : colour x = i
      · subst i
        exact h.2
      · simpa [fibre,e] using localRuns i

end
end LinearMatroid.ShiftHeight
