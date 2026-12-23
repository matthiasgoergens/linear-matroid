import LinearMatroid.Groups
import LinearMatroid.Residual
namespace LinearMatroid.Offline
open Residual

structure Batch where
  g : Group
  k : Nat

def batch (xs : IDs) (k : Nat) : Word := xs.map some ++ List.replicate k none
def full (ps : List Batch) : Word := ps.flatMap fun b => batch b.g.xs b.k
def rounded (l : Bool) (k : Nat) := if l then k/4 else (k+3)/4
def small (l : Bool) (ps : List Batch) : Word :=
  ps.flatMap fun b => batch b.g.rs (rounded l b.k)
def picked (a : Test) (ps : List Batch) : IDs := ps.flatMap fun b => b.g.pick a

@[simp] theorem keys_batch (xs : IDs) (k : Nat) : keys (batch xs k) = xs := by
  have hn : keys (List.replicate k none) = [] := by
    induction k with
    | zero => rfl
    | succ k ih => simpa [List.replicate_succ] using ih
  rw [batch,keys_append,hn,List.append_nil]
  induction xs <;> simp_all

theorem run_batch (f : Test) (xs : IDs) (k q : Nat) :
    run f (batch xs k) q = q + xs.countP f - k := by
  induction xs generalizing q with
  | nil =>
    simp only [batch,List.map_nil,List.nil_append,List.countP_nil,Nat.add_zero]
    induction k generalizing q with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,run,ih]; omega
  | cons x xs ih =>
    change run f (some x :: batch xs k) q = _
    rw [run, ih,List.countP_cons]; omega

end LinearMatroid.Offline
