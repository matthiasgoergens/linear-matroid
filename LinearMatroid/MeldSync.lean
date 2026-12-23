import LinearMatroid.Online

/-! One synchronisation with destructive melds. A leaf is an old state.
Each node ends in a path, with fresh side trees already evaluated and
their survivors inserted at the point of attachment. Their pending
reports enter via extra. -/
namespace LinearMatroid.MeldSync
open Sync Decision

def join (a b : Contents) : Contents :=
  ⟨a.live ++ b.live, a.deleted ++ b.deleted⟩

def finish (s r : Contents) (extra : Bag) : Contents :=
  ⟨r.live, r.deleted ++ extra ++ s.deleted⟩

/-- Derivation indexed by observed inputs, batches, computed and exact states.
Layout is the binomial-forest invariant at each individual batch. -/
inductive Flush : Nat → Nat → Contents → Contents → Prop
| leaf {s t : Contents} (ok : Same s t) (ops : List Sync.Mod) (extra : Bag)
    (rs : List Sweep.Layer) (lay : Layout (s.live ++ (evaluate ops).deleted) rs) :
    Flush 1 1
      (finish s ⟨(remove rs (delta s.live.length ops)).live ++ (evaluate ops).live,
        (remove rs (delta s.live.length ops)).deleted⟩ extra)
      (finish t (run t.live ops) extra)
| fork {i j a b : Nat} {s t u v : Contents}
    (left : Flush i a s t) (right : Flush j b u v)
    (ops : List Sync.Mod) (extra : Bag) (rs : List Sweep.Layer)
    (lay : Layout ((join s u).live ++ (evaluate ops).deleted) rs) :
    Flush (i+j) (a+b+1)
      (finish (join s u)
        ⟨(remove rs (delta (join s u).live.length ops)).live ++ (evaluate ops).live,
         (remove rs (delta (join s u).live.length ops)).deleted⟩ extra)
      (finish (join t v) (run (join t v).live ops) extra)

private theorem path {s t : Contents} (ok : Same s t) (ops : List Sync.Mod)
    (extra : Bag) {rs : List Sweep.Layer}
    (lay : Layout (s.live ++ (evaluate ops).deleted) rs) :
    Same (finish s ⟨(remove rs (delta s.live.length ops)).live ++ (evaluate ops).live,
        (remove rs (delta s.live.length ops)).deleted⟩ extra)
      (finish t (run t.live ops) extra) := by
  have h := Decision.epoch s.live ops lay
  have p := run_perm ok.1 ops
  exact ⟨h.1.trans p.1, ((h.2.trans p.2).append_right extra).append ok.2⟩

theorem correct {i a : Nat} {s t : Contents} (h : Flush i a s t) :
    Same s t ∧ a + 1 = 2*i := by
  induction h with
  | leaf ok ops extra rs lay => exact ⟨path ok ops extra lay, rfl⟩
  | fork l r ops extra rs lay hl hr =>
    refine ⟨path ?_ ops extra lay, by omega⟩
    exact ⟨hl.1.1.append hr.1.1, hl.1.2.append hr.1.2⟩

/-- Each observation consumes i available states and creates one.
An entirely fresh observation has i = a = 0. -/
inductive History : Nat → Nat → Nat → Prop
| start : History 0 0 0
| step {k m b i a : Nat} (prev : History k m b) (available : i ≤ m)
    (cost : a ≤ 2*i) : History (k+1) (m-i+1) (b+a)

theorem budget {k m b : Nat} (h : History k m b) : b + 2*m ≤ 2*k := by
  induction h <;> omega

end LinearMatroid.MeldSync
