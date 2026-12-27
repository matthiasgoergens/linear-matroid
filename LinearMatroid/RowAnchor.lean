import LinearMatroid.ActiveSpan

/-! Forcing vertices of a bipartite cover on the right defines a
submodular cost. A maximal optimal right side lifts spanning reports. -/
namespace LinearMatroid.RowAnchor
open ActiveSpan
variable {α β : Type}

def meet (a b : S α) : S α := fun i => a i ∧ b i

/-- q is the full cover cost with exactly the indicated right vertices.
The relation need records the right vertices forced by each cell. -/
structure Model (α β : Type) where
  q : S β → Nat
  sub : ∀ a b, q (meet a b) + q (join a b) ≤ q a + q b
  need : α → β → Prop
  best : S α → S β
  feasible : ∀ a x i, a x → need x i → best a i
  least : ∀ a z, (∀ x i, a x → need x i → z i) → q (best a) ≤ q z
  largest : ∀ a z, (∀ x i, a x → need x i → z i) →
    q z = q (best a) → inc z (best a)

namespace Model
variable (m : Model α β)

def value (a : S α) := m.q (m.best a)

theorem mono {a b : S α} (ab : inc a b) : m.value a ≤ m.value b :=
  m.least a _ fun x i h e => m.feasible b x i (ab x h) e

theorem uncross (a b : S α) :
    m.value (meet a b) + m.value (join a b) ≤ m.value a + m.value b := by
  apply Nat.le_trans _ (m.sub (m.best a) (m.best b))
  apply Nat.add_le_add
  · exact m.least _ _ fun x i h e =>
      ⟨m.feasible a x i h.1 e,m.feasible b x i h.2 e⟩
  · exact m.least _ _ fun x i h e => Or.elim h
      (fun l => Or.inl (m.feasible a x i l e)) (fun r => Or.inr (m.feasible b x i r e))

def cost : Cost α where
  r := m.value
  mono := m.mono
  dim a b c ab := by
    have h := m.uncross b (join a c)
    have g := m.mono (a := a) (b := meet b (join a c)) fun x e => ⟨ab x e,Or.inl e⟩
    have eq : join b (join a c) = join b c := by
      funext i; apply propext; specialize ab i; unfold join; grind
    rw [eq] at h
    omega

/-- A report attaining the full cost gives the exact maximal solution. -/
theorem recover {a b : S α} (ab : inc a b) (eq : m.value a = m.value b) :
    m.best a = m.best b := by
  have h := m.largest a (m.best b) (fun x i v e => m.feasible b x i (ab x v) e) eq.symm
  have g := m.largest b (m.best a) (fun x i v e => h i (m.feasible b x i v e)) eq
  funext i
  exact propext ⟨g i,h i⟩

end Model

/-- Exact for every sublist, with the same anchor a. -/
theorem anchored (f : Cost α) (a : S α) (l : List (Pair α))
    (ok : ∀ i ∈ l, inc i.2 i.1 ∧ gain f a i.1 = gain f a i.2) :
    f.r (collect a l Prod.fst) = f.r (collect a l Prod.snd) := by
  have u := reports f a a a (fun _ h => h) (fun _ h => h) l
    (fun i e => (ok i e).1)
  have eq : marginal f a l Prod.fst = marginal f a l Prod.snd := by
    unfold marginal
    rw [List.map_congr_left (l := l) (f := fun i => gain f a i.1)
      (g := fun i => gain f a i.2) (fun i e => (ok i e).2)]
  rw [eq] at u
  have sub (x y : S α) (h : inc y x) :
      inc (collect y l Prod.snd) (collect x l Prod.fst) := by
    clear u eq
    induction l generalizing x y with
    | nil => exact h
    | cons i l ih =>
      have v := (ok i (by simp)).1
      exact ih (fun j e => ok j (by simp [e])) _ _
        (fun j e => Or.elim e (fun g => Or.inl (h j g)) (fun g => Or.inr (v j g)))
  have := f.mono (sub a a (fun _ h => h))
  omega

/-- Extra cost forced by a sample, bounded by marginal costs at the
benchmark itself. The objective also saves one deletion per new row. -/
theorem extra (f : Cost α) (w : S α) (l : List (S α)) :
    f.r (l.foldl join w) ≤ f.r w + (l.map (gain f w)).sum := by
  induction l generalizing w with
  | nil => simp
  | cons x l ih =>
    have h := ih (join w x)
    have g : (l.map (gain f (join w x))).sum ≤ (l.map (gain f w)).sum := by
      clear ih h
      induction l with
      | nil => exact Nat.le_refl _
      | cons y l j =>
        exact Nat.add_le_add (smaller f w (join w x) y (fun _ e => Or.inl e)) j
    have := total f w x
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    omega
end LinearMatroid.RowAnchor
