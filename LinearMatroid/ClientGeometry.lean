import LinearMatroid.ScriptWords

namespace LinearMatroid.Runnable.ClientGeometry
open ClientIndex
variable {α β : Type} {W : Nat → List Bool} {A : Nat → Nat → Prop}
  {f : Forced} {H d : Nat}

def Runs (W : Nat → List Bool) (A : Nat → Nat → Prop) : Prog α → (α → Prop) → Prop
  | .ret v, Q => Q v
  | .ask x d k, Q => A d x ∧ Runs W A (k ((W x).getD d false)) Q

theorem seq {u : Prog α} {k : α → Prog β} {Q : α → Prop} {P : β → Prop}
    (h : Runs W A u Q) (next : ∀ a, Q a → Runs W A (k a) P) :
    Runs W A (u >>= k) P := by
  induction u with
  | ret a => exact next _ h
  | ask x d k ih =>
    rw [Runs] at h
    exact And.intro h.1 (ih _ h.2)

theorem pureRun {v : α} {Q : α → Prop} (h : Q v) : Runs W A (pure v) Q := h

theorem requests {u : Prog α} {Q : α → Prop} (h : Runs W A u Q)
    (x d : Nat) (b : Bool) (mem : ((x,d),b) ∈ actual W u) :
    A d x ∧ (W x).getD d false = b := by
  induction u with
  | ret => simp [actual] at mem
  | ask y i k ih =>
    rw [Runs] at h
    rw [actual, List.mem_cons] at mem
    rcases mem with eq | tail
    · simp only [Prod.mk.injEq] at eq
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
      exact ⟨h.1,rfl⟩
    exact ih _ h.2 tail

def sides (W : Nat → List Bool) (d : Nat) (L : List Nat) : Sides :=
  (L.filter (fun x => !(W x).getD d false), L.filter (fun x => (W x).getD d false))

theorem partitionRun (compat : Compatible f H W) (lt : d < H)
    (L : List Nat) (a : Sides) (ok : ∀ x ∈ L, A d x) :
    Runs W A (forIn L a (put f d)) (fun z =>
      z = (a.1 ++ (sides W d L).1, a.2 ++ (sides W d L).2)) := by
  induction L generalizing a with
  | nil => rw [List.forIn_nil]; apply pureRun; simp [sides]
  | cons x L ih =>
    rw [List.forIn_cons]
    have bit : Runs W A (treeAsk f x d) (fun b => b = (W x).getD d false) := by
      unfold treeAsk
      split
      next h => exact (compat.2 x _ h d lt).symm
      next => exact And.intro (ok x (by simp)) rfl
    have ask : Runs W A (put f d x a) (fun z => z = .yield
        (if (W x).getD d false then (a.1,a.2 ++ [x]) else (a.1 ++ [x],a.2))) := by
      unfold put
      apply seq bit
      rintro _ rfl
      split <;> apply pureRun <;> rfl
    apply seq ask
    rintro _ rfl
    specialize ih (ok := fun y hy => ok y (by simp [hy]))
    cases he : (W x).getD d false
    · simpa [sides, List.filter_cons, he, -List.getD_eq_getElem?_getD] using ih (a.1 ++ [x],a.2)
    · simpa [sides, List.filter_cons, he, -List.getD_eq_getElem?_getD] using ih (a.1,a.2 ++ [x])

theorem groupsRun {body : List Nat → Endpoints → Prog (ForInStep Endpoints)}
    (L : List (List Nat)) (a : Endpoints)
    (part : ∀ l ∈ L, ∀ o, Runs W A (body l o) (fun _ => True)) :
    Runs W A (forIn L a body) (fun _ => True) := by
  induction L generalizing a with
  | nil => rw [List.forIn_nil]; exact pureRun trivial
  | cons l L ih =>
    rw [List.forIn_cons]
    apply seq (part l (by simp) a)
    rintro (_|o) _
    · exact pureRun trivial
    exact ih o (fun g hg => part g (by simp [hg]))

/-- Only the two matroid minors and the large-component test remain
in this invariant. Empty recursive sides are harmless. -/
def Step (r : List Nat → Nat) (W : Nat → List Bool) (H : Nat)
    (A : Nat → Nat → Prop) (I : List Nat → List Nat → Nat → Prop) :=
  ∀ C L d, I C L d → d < H → ∀ g ∈ components r C L, H < g.length →
    (∀ x ∈ g, A d x) ∧
    I C (sides W d g).1 (d+1) ∧
    I ((sides W d g).1 ++ C) (sides W d g).2 (d+1)

variable {r : List Nat → Nat} {I : List Nat → List Nat → Nat → Prop}

theorem clientRun (compat : Compatible f H W) (step : Step r W H A I)
    (fuel : Nat) (C L : List Nat) (le : d ≤ H) (inv : I C L d) :
    Runs W A (clientM r H (treeAsk f) fuel C L d) (fun _ => True) := by
  induction fuel generalizing C L d with
  | zero => rw [clientM]; exact pureRun trivial
  | succ fuel ih =>
    rw [clientM]
    apply seq (Q := fun _ => True)
    case next => exact fun _ _ => pureRun trivial
    apply groupsRun
    intro g hg o
    dsimp only
    split
    · exact pureRun trivial
    next stop =>
      simp at stop
      have lt : d < H := by omega
      obtain ⟨ok, low, high⟩ := step C L d inv lt g hg (by omega)
      apply seq (partitionRun compat lt g ([],[]) ok)
      rintro _ rfl
      simp only [List.nil_append]
      have right (o' : Endpoints) :
          Runs W A
            (if (!(sides W d g).2.isEmpty) = true then do
              let res ← clientM r H (treeAsk f) fuel ((sides W d g).1 ++ C) (sides W d g).2 (d+1)
              pure (ForInStep.yield (o' ++ res)) else pure (ForInStep.yield o'))
            (fun _ => True) := by
        split
        · exact seq (ih _ _ lt high) (fun _ _ => pureRun trivial)
        exact pureRun trivial
      split
      · apply seq (ih _ _ lt low)
        exact fun _ _ => right _
      exact right _

open PrefixClasses ForestCount
variable {n : Nat} {graph : (Fin n → Bool) → Edges n}

def Geometry (r : List Nat → Nat) (E : List Nat) (H : Nat)
    (graph : (Fin n → Bool) → Edges n) (index : Nat → Option (Fin n)) :=
  ∀ W : Nat → List Bool, (∀ x, (W x).length = H) →
    ∃ (a : Input graph H) (I : List Nat → List Nat → Nat → Prop),
      I [] E 0 ∧ Step r W H (fun d x =>
        ∃ i, index x = some i ∧ a.W i = W x ∧ a.asked d i) I

theorem model {E : List Nat} {index : Nat → Option (Fin n)}
    (geom : Geometry r E H graph index) (nd : E.Nodup) (f : Forced) :
    ∀ s ∈ scripts (tree r E f H), ∃ a : Input graph H, Realizes index a s := by
  apply word_model r E f H nd index
  intro W compat
  obtain ⟨a, I, start, step⟩ := geom W compat.1
  refine ⟨a, ?_⟩
  intro x d b mem
  obtain ⟨⟨i, hi, eq, asked⟩, ans⟩ :=
    requests (clientRun compat step (H+1) [] E (Nat.zero_le _) start) x d b mem
  refine ⟨i, hi, asked, ?_⟩
  have lt : d < (W x).length := by rw [compat.1]; exact asked.1
  rw [eq, List.getElem?_eq_getElem lt]
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt] using ans

theorem comparison_bound (w : Nat → Nat) (lt : Nat → Nat → Bool)
    (ord : ∀ x y, lt x y = decide (w x < w y)) (anchors : List Nat)
    (sorted : anchors.Pairwise (fun a b => w a ≤ w b))
    {E : List Nat} (f : Forced) (nd : E.Nodup) {index : Nat → Option (Fin n)}
    (geom : Geometry r E (heightOf anchors.length) graph index)
    {k : Nat} (large : heightOf anchors.length < 2^k) :
    2 * (((play (simAsk (candidates r E f (heightOf anchors.length)) anchors
              (heightOf anchors.length) f)
            (tree r E f (heightOf anchors.length))).run ⟨initial E f, 0⟩).cost lt)
      ≤ 15 * (5*n+n*k + E.length) + 24 :=
  split_play_from_components w lt ord anchors sorted r E f nd index (model geom nd f) large

end LinearMatroid.Runnable.ClientGeometry
