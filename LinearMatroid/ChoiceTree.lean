import Std

/-! First differences of a list of state answers. The natural-valued
priority is only used to specify the hidden comparison order. -/
namespace LinearMatroid.ChoiceTree
open Classical
variable {α : Type}

abbrev Answer (α : Type) := α → Bool

def first (w : α → Nat) (a b : Answer α) (x : α) :=
  a x ≠ b x ∧ ∀ y, w y < w x → a y = b y

def critical (w : α → Nat) (as : List (Answer α)) (x : α) :=
  ∃ a ∈ as, ∃ b ∈ as, first w a b x

private theorem parts {β : Type} (p : β → Bool) (l : List β) :
    (l.filter p).length + (l.filter (fun y => !(p y))).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih => cases eq : p x <;> simp [eq] <;> omega

/-- Distinct labels deciding any pair of state answers fit in one
fewer slot than there are answers. Duplicate answers are permitted. -/
theorem width (w : α → Nat) (labels : List α) (as : List (Answer α))
    (order : labels.Pairwise (fun x y => w x < w y))
    (live : ∀ x ∈ labels, critical w as x) :
    labels.length ≤ as.length - 1 := by
  cases eLabels : labels with
  | nil => simp
  | cons x xs =>
    rw [eLabels] at order live
    obtain ⟨early,sorted⟩ := List.pairwise_cons.mp order
    let p := fun a : Answer α => a x
    let l := as.filter p
    let r := as.filter (fun a => !(p a))
    have both : 0 < l.length ∧ 0 < r.length := by
      obtain ⟨a,ha,b,hb,ne,_⟩ := live x (by simp)
      have h (s : List (Answer α)) (u : Answer α) (mem : u ∈ s) :
          0 < s.length := List.length_pos_of_mem mem
      cases e : a x
      · have f : b x = true := by grind
        exact ⟨h _ b (by simp [l,p,hb,f]), h _ a (by simp [r,p,ha,e])⟩
      · have f : b x = false := by grind
        exact ⟨h _ a (by simp [l,p,ha,e]), h _ b (by simp [r,p,hb,f])⟩
    have split (y : α) (hy : y ∈ xs) : critical w l y ∨ critical w r y := by
      obtain ⟨a,ha,b,hb,f⟩ := live y (by simp [hy])
      have eq := f.2 x (early y hy)
      cases e : a x
      · exact Or.inr ⟨a,by simp [r,p,ha,e],b,by simp [r,p,hb,←eq,e],f⟩
      · exact Or.inl ⟨a,by simp [l,p,ha,e],b,by simp [l,p,hb,←eq,e],f⟩
    let q := fun y => decide (critical w l y)
    have hl := width w _ l (sorted.filter q) (by simp [q])
    have hr := width w _ r (sorted.filter (fun y => !(q y))) (by
      intro y hy
      simp [q] at hy
      exact (split y hy.1).resolve_left hy.2)
    have size : l.length + r.length = as.length := parts p as
    have := parts q xs
    rw [List.length_cons]
    omega
termination_by labels.length
decreasing_by all_goals rw [eLabels]; exact Nat.lt_succ_of_le (List.length_filter_le _ _)

def combine (side : α → Bool) (a b : Answer α) : Answer α :=
  fun y => if side y then a y else b y

/-- Combining two alternatives cannot create a new deciding label.
Answers are extended by zero outside their own child. -/
theorem inherit_first (w : α → Nat) (side : α → Bool)
    (a b c d : Answer α) (x : α)
    (left : ∀ y, side y = false → a y = c y)
    (right : ∀ y, side y = true → b y = d y)
    (h : first w (combine side a b) (combine side c d) x) :
    first w a c x ∨ first w b d x := by
  unfold first combine at *
  cases e : side x
  · right
    constructor
    · simpa [e] using h.1
    intro y hy
    cases f : side y
    · simpa [f] using h.2 y hy
    exact right y f
  · left
    constructor
    · simpa [e] using h.1
    intro y hy
    cases f : side y
    · exact left y f
    simpa [f] using h.2 y hy

end LinearMatroid.ChoiceTree
