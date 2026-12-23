import LinearMatroid.TwoExecute

/-! Structural work semantics of the executable solver. A scan pays one
unit per constructor and label. Nested scans pay at every subtree.
Local fixed-block operations count as primitives. The walk is metered
separately. The meter itself is ghost instrumentation. -/
namespace LinearMatroid.Two.Direct
open Offline Comparison

theorem mass_dual (s : Tree) : mass (dual s) = mass s := by
  induction s <;> simp_all [mass,dual]

/-- Covers a traversal that scans its subtree at each node, e.g. ids
with list append, or dual with two size evaluations (two such charges). -/
def scans : Tree → Nat
  | .nil => 1
  | .join a b => scans a + scans b + mass (.join a b)
  | .batch a xs k j => scans a + mass (.batch a xs k j)

theorem scans_le {s : Tree} {M : Nat} (h : mass s ≤ M) : scans s ≤ mass s * M := by
  induction s with
  | nil => simp [scans,mass] at *; omega
  | join a b ia ib =>
    simp only [scans,mass,Nat.add_mul,Nat.one_mul] at *
    have := ia (by omega)
    have := ib (by omega)
    omega
  | batch a xs k j ih =>
    simp only [scans,mass,Nat.add_mul,Nat.one_mul] at *
    have := ih (by omega)
    omega

namespace Meter

structure Run where
  answer : Work Test
  steps : Nat
  probe : Nat -- charge for each future call to the returned mask

abbrev Fee := Oracle → Tree → Nat
abbrev Engine := Tree → Oracle → Run

def leaf (s : Tree) (le : Oracle) : Run :=
  ⟨small s le, scans s + mass s + 1, n s + 1⟩

/-- The sample mask is called once per representative. Pruning tests each
arrival twice. Only the residual mask survives in the returned closure. -/
def pass (fee : Fee) (rec : Engine) (s : Tree) (le : Oracle) : Run :=
  if n s ≤ block then leaf s le else
    let p := batch le s
    let data := Eight.sampleData p.val
    let a := rec data.1 le
    let zs := data.2 a.answer.val
    let m := fun x => decide (x ∈ zs)
    let b := rec (prune s m) le
    let setup := fee le s + 4*scans p.val + scans data.1 +
      n data.1 * a.probe + mass s + 2*n s*(zs.length+1)
    ⟨⟨fun x => m x || b.answer.val x, p.calls + a.answer.calls + b.answer.calls⟩,
      setup + a.steps + b.steps, zs.length + 2 + b.probe⟩

def run (fee : Fee) : Nat → Engine
  | 0 => leaf
  | f+1 => fun s le =>
    let start := 2*scans s + mass s + 1
    if n s ≤ 2*rank s then
      let a := pass fee (run fee f) s le
      ⟨a.answer,start+a.steps,a.probe⟩
    else
      let a := pass fee (run fee f) (dual s) (fun x y => le y x)
      ⟨⟨fun x => !a.answer.val x,a.answer.calls⟩,
        start+2*scans s+a.steps,a.probe+1⟩

theorem erase_pass (fee : Fee) (rec : Engine) (s : Tree) (le : Oracle) :
    (pass fee rec s le).answer = phase (fun t o => (rec t o).answer) s le := by
  unfold pass phase
  split <;> rfl

theorem erase (fee : Fee) (f : Nat) (s : Tree) (le : Oracle) :
    (run fee f s le).answer = loop f s le := by
  induction f generalizing s le with
  | zero => rfl
  | succ f ih =>
    simp only [run,loop]
    split <;> simp only [erase_pass,ih]

structure Output where
  result : Work IDs
  steps : Nat

/-- Pay to create and filter the output, and allow one oracle wrapper
per recursive level in addition to tie breaking and the actual query. -/
def execute (fee : Fee) (s : Tree) (le : Oracle) : Output :=
  let a := run fee (n s) s (tie le)
  ⟨⟨(ids s).filter (fun x => !a.answer.val x),a.answer.calls⟩,
    a.steps + 2*scans s + n s*(a.probe+1) + a.answer.calls*(n s+2)⟩

theorem execute_eq (fee : Fee) (s : Tree) (le : Oracle) :
    (execute fee s le).result = solve s le := by simp only [execute,erase,solve]

end Meter
end LinearMatroid.Two.Direct
