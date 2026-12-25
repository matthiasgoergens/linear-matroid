import LinearMatroid.ClientGeometry
import LinearMatroid.InducedExchange
import LinearMatroid.OrderedBasis

namespace LinearMatroid.Runnable.IndexedGraph
open ExchangeCuts PrefixClasses ForestCount
open scoped Classical

def index (E : List Nat) (x : Nat) : Option (Fin E.length) :=
  if h : E.idxOf x < E.length then some ⟨_,h⟩ else none

theorem idx (E : List Nat) {x : Nat} (hx : x ∈ E) :
    ∃ i, index E x = some i ∧ E.get i = x := by
  have h := List.idxOf_lt_length_iff.mpr hx
  exact ⟨⟨_,h⟩, by simp [index,h], List.getElem_idxOf h⟩

def color (E B : List Nat) (i : Fin E.length) := decide (E.get i ∈ B)

def decode (E : List Nat) (b : Fin E.length → Bool) :=
  E.filter fun x => ((index E x).map b).getD false

theorem decoded {E B : List Nat} (sub : B ⊆ E) (x : Nat) :
    x ∈ decode E (color E B) ↔ x ∈ B := by
  by_cases h : x ∈ E
  · obtain ⟨i, hi, eq⟩ := idx E h
    change E[i.val] = x at eq
    simp [decode, color, h, hi, eq]
  · simp [decode, h, show x ∉ B from fun m => h (sub m)]

noncomputable def graph (r : List Nat → Nat) (E : List Nat)
    (b : Fin E.length → Bool) : Edges E.length :=
  ((List.finRange E.length).flatMap fun i =>
    (List.finRange E.length).map (Prod.mk i)).filter fun e =>
      decide (Exchange r [] E (decode E b) (E.get e.1) (E.get e.2))

variable {r : List Nat → Nat} {E B : List Nat}

theorem edge (law : Lawful r) (sub : B ⊆ E) (e : Fin E.length × Fin E.length) :
    e ∈ graph r E (color E B) ↔ Exchange r [] E B (E.get e.1) (E.get e.2) := by
  have full := law.ext (decode E (color E B) ++ []) (B ++ []) (by simp [decoded sub])
  have swap := law.ext (E.get e.2 :: ((decode E (color E B)).filter (· != E.get e.1) ++ []))
    (E.get e.2 :: (B.filter (· != E.get e.1) ++ [])) (by simp [decoded sub])
  unfold graph
  rw [List.mem_filter, decide_eq_true_eq, and_iff_right
    (List.mem_flatMap.mpr ⟨e.1, List.mem_finRange _, List.mem_map.mpr
      ⟨e.2,List.mem_finRange _,rfl⟩⟩)]
  simp only [Exchange, decoded sub, swap, full]

/-- The potential needs strictness only on exchange edges. One extra
bit for losers suffices, even when all words are identical. -/
def offset {n : Nat} (b : Fin n → Bool) (i : Fin n) : Fin n :=
  ⟨if b i then 0 else min 1 (n-1), by have := i.isLt; split <;> omega⟩

theorem inputs (law : Lawful r) (E : List Nat) {H : Nat}
    (W : Nat → List Bool) (len : ∀ x, (W x).length = H) :
    ∃ B, Basis r [] E B ∧
      (∀ x y, Exchange r [] E B x y →
        SplitCode.suffix E.length (W x) ≤ SplitCode.suffix E.length (W y)) ∧
      ∃ a : Input (graph r E) H, a.basis = color E B ∧ ∀ i, a.W i = W (E.get i) := by
  obtain ⟨B,b,ord⟩ := orderedBasis law E (fun x => SplitCode.suffix E.length (W x))
  have orient (e) (he : e ∈ graph r E (color E B)) :
      color E B e.1 = true ∧ color E B e.2 = false := by
    obtain ⟨inB,_,out,_⟩ := (edge law b.1 e).mp he
    exact ⟨decide_eq_true inB, decide_eq_false out⟩
  refine ⟨B,b,ord,⟨color E B, fun i => W (E.get i), offset (color E B),
    fun _ => len _, orient, ?_⟩,rfl,fun _ => rfl⟩
  intro e he
  refine ⟨ord _ _ ((edge law b.1 e).mp he), ?_⟩
  obtain ⟨left,right⟩ := orient e he
  have diff : e.1.val ≠ e.2.val := by
    intro eq
    rw [Fin.ext eq, right] at left
    contradiction
  simp only [offset, left, right, Bool.false_eq_true, ↓reduceIte]
  omega

end LinearMatroid.Runnable.IndexedGraph
