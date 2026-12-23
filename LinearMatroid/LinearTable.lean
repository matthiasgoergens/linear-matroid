import LinearMatroid.RamBasic
import Std.Data.TreeSet

/-! Direct addressing for word labels. A table gets an untouched interval
of zero-filled RAM. The register holding its base and a label form one
indexed memory operand. The word width must accommodate all the intervals
and their addresses. Only written cells are touched, independent of the
address range. A caller reserving blocks of stride U uses labels below U.

The Lean evaluator simulates the contents of a block with a persistent
TreeSet. Its evaluation time is separate from the RAM charge. The machine
below works directly with memory words. Each transition is one instruction
and the simulation theorem relates the evaluator to that machine. -/
namespace LinearMatroid.Ram
open Offline

namespace Table

abbrev Memory := Nat → Bool

def write (μ : Memory) (i : Nat) : Memory :=
  fun j => if i = j then true else μ j

/-- The fields of each state represent registers. The list register
holds the address of the current input cell. A query starts at load. -/
inductive State where
  | branch (xs : IDs) (μ : Memory)
  | fetch (xs : IDs) (μ : Memory)
  | store (xs : IDs) (μ : Memory) (x : Nat)
  | advance (xs : IDs) (μ : Memory)
  | ready (μ : Memory)
  | load (μ : Memory) (x : Nat)
  | result (b : Bool)

def step (base : Nat) : State → State
  | .branch xs μ => if xs.isEmpty then .ready μ else .fetch xs μ
  | .fetch xs μ => .store xs μ (xs.headD 0)
  | .store xs μ x => .advance xs (write μ (base+x))
  | .advance xs μ => .branch xs.tail μ
  | .load μ x => .result (μ (base+x))
  | st => st

def run (base : Nat) : Nat → State → State
  | 0, st => st
  | t+1, st => run base t (step base st)

/-- The final memory as a mathematical function. -/
def marked (base : Nat) (xs : IDs) (μ : Memory) : Memory :=
  fun i => (decide (base ≤ i) && decide (i-base ∈ xs)) || μ i

private theorem marked_cons (base x : Nat) (xs : IDs) (μ : Memory) :
    marked base xs (write μ (base+x)) = marked base (x::xs) μ := by
  funext i
  by_cases h : base ≤ i
  · have e : base+x = i ↔ i-base = x := by omega
    simp [marked,write,h,e]
    grind
  · have e : base+x ≠ i := by omega
    simp [marked,write,h,e]

theorem execute (base : Nat) (xs : IDs) (μ : Memory) :
    run base (4*xs.length+1) (.branch xs μ) = .ready (marked base xs μ) := by
  induction xs generalizing μ with
  | nil =>
    have id : marked base [] μ = μ := by funext i; simp [marked]
    rw [id]; rfl
  | cons x xs ih =>
    rw [List.length_cons,show 4*(xs.length+1)+1 = 4*xs.length+1+4 by omega]
    change run base (4*xs.length+1) (.branch xs (write μ (base+x))) = _
    rw [ih,marked_cons]

theorem untouched (base U : Nat) (xs : IDs) (μ : Memory) (bound : ∀ x ∈ xs, x < U)
    (i : Nat) (outside : i < base ∨ base+U ≤ i) : marked base xs μ i = μ i := by
  by_cases h : base ≤ i
  · have miss : i-base ∉ xs := fun m => by have := bound _ m; omega
    simp [marked,miss]
  · simp [marked,h]

/-- The simulation records just the addresses that have been set. -/
def build : IDs → Std.TreeSet Nat → Run (Std.TreeSet Nat)
  | [], seen => ⟨seen,1⟩
  | x::xs, seen =>
    let b := build xs (seen.insert x)
    ⟨b.val,b.steps+4⟩

theorem build_val (xs : IDs) (seen : Std.TreeSet Nat) (x : Nat) :
    (build xs seen).val.contains x = (decide (x ∈ xs) || seen.contains x) := by
  induction xs generalizing seen with
  | nil => simp [build]
  | cons y ys ih =>
    rw [build]
    simp only [ih,Std.TreeSet.contains_insert,List.mem_cons]
    by_cases h : y = x <;> simp [h,Ne.symm] <;> grind

theorem build_steps (xs : IDs) (seen : Std.TreeSet Nat) :
    (build xs seen).steps = 4*xs.length+1 := by
  induction xs generalizing seen <;> simp [build, *] <;> omega

end Table

/-- The extra 16 units allow for taking a fresh block by advancing the
arena pointer, entering the loop and returning its base. -/
def makeTable (xs : IDs) : Run Test :=
  let t := Table.build xs ∅
  ⟨t.val.contains,t.steps+16⟩

@[simp] theorem makeTable_val (xs : IDs) :
    (makeTable xs).val = fun x => decide (x ∈ xs) := by
  funext x
  simp [makeTable,Table.build_val]

theorem makeTable_steps (xs : IDs) : (makeTable xs).steps ≤ 100*(xs.length+1) := by
  simp only [makeTable,Table.build_steps]
  omega

/-- Full construction trace and one indexed read. A block may be
embedded in arbitrary memory. No freshness outside this block is needed. -/
theorem makeTable_machine (xs : IDs) (base U : Nat) (μ : Table.Memory)
    (bound : ∀ x ∈ xs, x < U) (fresh : ∀ x < U, μ (base+x) = false) :
    ∃ ν : Table.Memory,
      Table.run base ((makeTable xs).steps-16) (.branch xs μ) = .ready ν ∧
      (∀ x < U, Table.step base (.load ν x) = .result ((makeTable xs).val x)) ∧
      ∀ i, i < base ∨ base+U ≤ i → ν i = μ i := by
  refine ⟨Table.marked base xs μ,?_,?_,Table.untouched base U xs μ bound⟩
  · simp only [makeTable,Table.build_steps,Nat.add_sub_cancel,Table.execute]
  · intro x hx
    simp [Table.step,Table.marked,fresh x hx]

/-! Optional executable dense scratch space. Pay for all U cells once.
To reuse it, clear the previous labels, then mark the new ones. Pass in
a uniquely owned array for in-place updates. Only one table is live per
scratch block, so this variant is for sequential uses. -/
namespace DenseTable

def init (U : Nat) : Run (Array Bool) := ⟨Array.replicate U false,16*U+32⟩

def lookup (t : Array Bool) (x : Nat) : Run Bool :=
  ⟨t[x]?.getD false,16⟩

def Holds (t : Array Bool) (xs : IDs) :=
  ∀ x, (lookup t x).val = decide (x ∈ xs)

theorem init_spec (U : Nat) :
    (init U).val.size = U ∧ Holds (init U).val [] ∧ (init U).steps = 16*U+32 := by
  refine ⟨by simp [init],?_,rfl⟩
  intro x
  simp only [lookup,init,Array.getElem?_replicate]
  split <;> simp

/-- Each frame performs a label read, bounds check and at most one
indexed store. The empty frame simply returns the buffer. -/
def fill (b : Bool) : IDs → Array Bool → Run (Array Bool)
  | [], t => ⟨t,8⟩
  | x::xs, t =>
    let a := fill b xs (t.setIfInBounds x b)
    ⟨a.val,a.steps+32⟩

theorem fill_spec (b : Bool) (xs : IDs) (t : Array Bool) :
    (fill b xs t).val.size = t.size ∧ (fill b xs t).steps = 32*xs.length+8 ∧
    ∀ x, (lookup (fill b xs t).val x).val =
      if x ∈ xs ∧ x < t.size then b else (lookup t x).val := by
  induction xs generalizing t with
  | nil => simp [fill]
  | cons y ys ih =>
    obtain ⟨size,cost,read⟩ := ih (t.setIfInBounds y b)
    simp only [fill,size,Array.size_setIfInBounds,cost,List.length_cons]
    refine ⟨trivial,by omega,?_⟩
    intro x
    rw [read,Array.size_setIfInBounds]
    simp only [lookup,Array.getElem?_setIfInBounds,List.mem_cons]
    by_cases h : t.size ≤ x
    · by_cases e : y = x <;> simp [e,Nat.not_lt.mpr h]
    · have hx := Nat.lt_of_not_ge h
      by_cases e : x = y
      · subst y; simp [hx]
      · simp [e,Ne.symm e]

def replace (old fresh : IDs) (t : Array Bool) : Run (Array Bool) :=
  let c := fill false old t
  let a := fill true fresh c.val
  ⟨a.val,c.steps+a.steps+24⟩

theorem replace_spec (old fresh : IDs) (t : Array Bool) (h : Holds t old)
    (bound : ∀ x ∈ fresh, x < t.size) :
    (replace old fresh t).val.size = t.size ∧ Holds (replace old fresh t).val fresh ∧
      (replace old fresh t).steps = 32*(old.length+fresh.length)+40 := by
  obtain ⟨s,c,r⟩ := fill_spec false old t
  obtain ⟨s',c',r'⟩ := fill_spec true fresh (fill false old t).val
  simp only [replace,s',s,c,c']
  refine ⟨trivial,?_,by omega⟩
  intro x
  rw [r',s,r,h]
  by_cases f : x ∈ fresh
  · simp [f,bound x f]
  · by_cases e : x ∈ old
    · have hx : x < t.size := by
        apply Nat.lt_of_not_ge
        intro miss
        have a := h x
        unfold lookup at a
        rw [Array.getElem?_eq_none miss] at a
        simp [e] at a
      simp [e,f,hx]
    · simp [e,f]

end DenseTable
end LinearMatroid.Ram
