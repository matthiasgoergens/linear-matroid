import Std

/-! ACTIVE_SCALE.md. A maximal slot assignment reveals all edges of
every bounded-degree peeling, including intermediate degree tests. -/
namespace LinearMatroid.ActiveScale

variable {E V : Type} {inc : E → V → Prop} {t : Nat} {G F : E → Prop}

def fits (inc : E → V → Prop) (t : Nat) (F : E → Prop) :=
  ∃ q : E → V × Nat, (∀ e, F e → inc e (q e).1 ∧ (q e).2 ≤ t) ∧
    ∀ e f, F e → F f → q e = q f → e = f

def insertEdge (F : E → Prop) (e : E) : E → Prop := fun f => f = e ∨ F f

structure Basis (inc : E → V → Prop) (t : Nat) (G F : E → Prop) : Prop where
  sub : ∀ e, F e → G e
  ok : fits inc t F
  maximal : ∀ e, G e → ¬ F e → ¬ fits inc t (insertEdge F e)

/-- The incident edges can be numbered using t slots, leaving slot t free. -/
def low (inc : E → V → Prop) (t : Nat) (F : E → Prop) (x : V) :=
  ∃ i : E → Nat, (∀ e, F e → inc e x → i e < t) ∧
    ∀ e f, F e → inc e x → F f → inc f x → i e = i f → e = f

def cut (inc : E → V → Prop) (x : V) (F : E → Prop) : E → Prop :=
  fun e => F e ∧ ¬ inc e x

/-- Reattach the peeled star. The extra edge either uses the spare slot
at x or already has a slot in the residual assignment. -/
theorem restore {x : V} {e : E} (deg : low inc t F x)
    (rest : fits inc t (cut inc x (insertEdge F e))) :
    fits inc t (insertEdge F e) := by
  classical
  obtain ⟨i, small, uniq⟩ := deg
  obtain ⟨q, good, inj⟩ := rest
  let p (f : E) : V × Nat := if inc f x then (x, if f = e then t else i f) else q f
  have off (f : E) (hf : insertEdge F e f) (no : ¬ inc f x) : (q f).1 ≠ x :=
    fun eq => no (eq ▸ (good f ⟨hf, no⟩).1)
  refine ⟨p, ?_, ?_⟩
  · intro f hf
    by_cases h : inc f x
    · simp only [p, ite_eq_left h]
      exact ⟨h, by unfold insertEdge at hf; split <;> grind⟩
    · simpa [p, h] using good f ⟨hf,h⟩
  · intro f g hf hg eq
    by_cases a : inc f x <;> by_cases b : inc g x
    · simp [p,a,b] at eq
      unfold insertEdge at hf hg
      split at eq <;> split at eq <;> grind
    · exact False.elim (off g hg b (by simpa [p,a,b] using congrArg Prod.fst eq.symm))
    · exact False.elim (off f hf a (by simpa [p,a,b] using congrArg Prod.fst eq))
    · exact inj f g ⟨hf,a⟩ ⟨hg,b⟩ (by simpa [p,a,b] using eq)

theorem restrict {H : E → Prop} (ok : fits inc t F)
    (sub : ∀ e, H e → F e) : fits inc t H := by
  obtain ⟨q,good,inj⟩ := ok
  exact ⟨q,fun e he => good e (sub e he),
    fun e f he hf => inj e f (sub e he) (sub f hf)⟩

theorem peel (base : Basis inc t G F) {x : V} (deg : low inc t F x) :
    (∀ e, inc e x → (G e ↔ F e)) ∧
      Basis inc t (cut inc x G) (cut inc x F) := by
  constructor
  · intro e h
    refine ⟨fun g => ?_, base.sub e⟩
    apply Classical.byContradiction
    intro miss
    apply base.maximal e g miss
    exact restore deg (restrict base.ok (by unfold cut insertEdge; grind))
  · refine ⟨fun e he => ⟨base.sub e he.1, he.2⟩,
      restrict base.ok (fun _ he => he.1), ?_⟩
    intro e he no added
    have miss : ¬ F e := fun f => no ⟨f, he.2⟩
    apply base.maximal e he.1 miss
    exact restore deg (restrict added (by unfold cut insertEdge; grind))

/-- The active proposals form an initial segment of the sorted list.
Every hit survives any exclusion test when the cap covers that segment. -/
theorem truncate (hits rest : List E) (allowed : E → Prop) (cap : Nat)
    (short : hits.length ≤ cap) (e : E) :
    (e ∈ (hits ++ rest).take cap ∧ e ∈ hits ∧ allowed e) ↔
      (e ∈ hits ∧ allowed e) := by
  refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
  rw [List.take_append, List.take_of_length_le short]
  exact List.mem_append_left _ h.1

/-- A sampled degree in the top band below d supplies a trial with
only the upper tail as additional overflows. -/
theorem band (deg : E → Nat) (d a : Nat) (upper : E → Prop)
    (trial : a ≤ d) (top : ∀ x, deg x ≤ d → ¬ upper x → deg x ≤ a)
    (x : E) : (a < deg x → upper x ∨ d < deg x) ∧
        (d < deg x → a < deg x) := by
  grind

end LinearMatroid.ActiveScale
