import Std

/-! Priority matching, with arbitrary fixed ordering of active edges. -/
namespace LinearMatroid.OrderedMatching
open Classical
noncomputable section
variable {α β : Type}

def drop (s : α → Prop) (x : α) : α → Prop := fun a => s a ∧ a ≠ x

def run (s : α → Prop) (t : β → Prop) : List (α × β) → List (α × β)
  | [] => []
  | (a,b)::es =>
    if s a ∧ t b then (a,b)::run (drop s a) (drop t b) es else run s t es

def free (s : α → Prop) (t : β → Prop) : List (α × β) → (α → Prop) × (β → Prop)
  | [] => (s,t)
  | (a,b)::es =>
    if s a ∧ t b then free (drop s a) (drop t b) es else free s t es

/-- More rows and fewer keys leave more rows and fewer keys free. -/
theorem dominance (es : List (α × β)) (s S : α → Prop) (t T : β → Prop)
    (rows : ∀ x, s x → S x) (keys : ∀ y, T y → t y) :
    (∀ x, (free s t es).1 x → (free S T es).1 x) ∧
    (∀ y, (free S T es).2 y → (free s t es).2 y) := by
  induction es generalizing s S t T with
  | nil => exact ⟨rows,keys⟩
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    simp only [free]
    split <;> split <;> apply ih <;> grind [drop]

theorem endRow (es : List (α × β)) (s : α → Prop) (t : β → Prop) (x : α) :
    (free s t es).1 x ↔ s x ∧ x ∉ (run s t es).map Prod.fst := by
  induction es generalizing s t with
  | nil => simp [free,run]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    rw [free,run]
    split <;> simp [ih,drop] <;> grind

theorem endKey (es : List (α × β)) (s : α → Prop) (t : β → Prop) (x : β) :
    (free s t es).2 x ↔ t x ∧ x ∉ (run s t es).map Prod.snd := by
  induction es generalizing s t with
  | nil => simp [free,run]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    rw [free,run]
    split <;> simp [ih,drop] <;> grind

theorem distinctKeys (es : List (α × β)) (s : α → Prop) (t : β → Prop) :
    ((run s t es).map Prod.snd).Nodup ∧ ∀ x ∈ (run s t es).map Prod.snd, t x := by
  induction es generalizing s t with
  | nil => simp [run]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    rw [run]
    split
    · specialize ih (drop s a) (drop t b)
      simp only [List.map_cons,List.nodup_cons,List.mem_cons]
      unfold drop at *
      grind
    · exact ih _ _

theorem distinctRows (es : List (α × β)) (s : α → Prop) (t : β → Prop) :
    ((run s t es).map Prod.fst).Nodup ∧ ∀ x ∈ (run s t es).map Prod.fst, s x := by
  induction es generalizing s t with
  | nil => simp [run]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    rw [run]
    split
    · specialize ih (drop s a) (drop t b)
      simp only [List.map_cons,List.nodup_cons,List.mem_cons]
      unfold drop at *
      grind
    · exact ih _ _

theorem longer (es : List (α × β)) (s S : α → Prop) (t : β → Prop)
    (rows : ∀ x, s x → S x) : (run s t es).length ≤ (run S t es).length := by
  have sub : (run s t es).map Prod.snd ⊆ (run S t es).map Prod.snd := by
    intro y m
    have f := (dominance es s S t t rows (fun _ => id)).2 y
    rw [endKey,endKey] at f
    have := (distinctKeys es s t).2 y m
    grind
  simpa using (distinctKeys es s t).1.length_le_of_subset sub

/-- An absent row enters iff some incident edge sees an available
key at that point in the original pilot. -/
def test (s : α → Prop) (t : β → Prop) (x : α) : List (α × β) → Prop
  | [] => False
  | (a,b)::es =>
    (a = x ∧ t b) ∨
      if s a ∧ t b then test (drop s a) (drop t b) x es else test s t x es

def add (s : α → Prop) (x : α) := fun a => s a ∨ a = x

theorem enters (es : List (α × β)) (s : α → Prop) (t : β → Prop)
    (x : α) (out : ¬ s x) :
    test s t x es ↔ x ∈ (run (add s x) t es).map Prod.fst := by
  induction es generalizing s t with
  | nil => simp [test,run]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    rw [test,run]
    by_cases eq : a = x
    · subst a
      by_cases key : t b <;> simp [add,key,out,ih]
    · have d : drop (add s x) a = add (drop s a) x := by
        funext v
        unfold drop add
        grind
      have h : add s x a ↔ s a := by simp [add,eq]
      simp only [h,d,ih s t out,ih (drop s a) (drop t b) (fun h => out h.1)]
      split <;> simp [eq,Ne.symm eq]

/-- Keeping every matched endpoint suffices to replay the entire answer. -/
theorem replay (es : List (α × β)) (s S : α → Prop) (t T : β → Prop)
    (rows : ∀ x, S x → s x) (keys : ∀ y, T y → t y)
    (keepR : ∀ x ∈ (run s t es).map Prod.fst, S x)
    (keepK : ∀ y ∈ (run s t es).map Prod.snd, T y) :
    run S T es = run s t es := by
  induction es generalizing s S t T with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    rw [run] at keepR keepK
    rw [run,run]
    by_cases h : s a ∧ t b
    · simp only [ite_eq_left h,List.map_cons,List.mem_cons] at keepR keepK
      rw [ite_eq_left (And.intro (keepR a (.inl rfl)) (keepK b (.inl rfl))),ite_eq_left h]
      congr 1
      apply ih
      · exact fun x p => ⟨rows x p.1,p.2⟩
      · exact fun y p => ⟨keys y p.1,p.2⟩
      · exact fun x m => ⟨keepR x (.inr m), ((distinctRows es (drop s a) (drop t b)).2 x m).2⟩
      · exact fun y m => ⟨keepK y (.inr m), ((distinctKeys es (drop s a) (drop t b)).2 y m).2⟩
    · have h' : ¬ (S a ∧ T b) := fun p => h ⟨rows a p.1,keys b p.2⟩
      simp only [ite_eq_right h,ite_eq_right h'] at *
      exact ih s S t T rows keys keepR keepK

end
end LinearMatroid.OrderedMatching
