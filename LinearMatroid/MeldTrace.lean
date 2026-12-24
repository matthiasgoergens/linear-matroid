import LinearMatroid.MeldSync
import LinearMatroid.MeldCosts
import LinearMatroid.TwoExecute
import LinearMatroid.TwoInvariant

/-! Histories use linear ownership: each meld consumes its two inputs.
Reports are in syntax order. Independent branches may be interleaved by
retaining event positions. Keys are occurrence ranks after tie breaking. -/
namespace LinearMatroid.MeldTrace
open Sync MeldSync
abbrev Ops := List Sync.Mod

inductive Program where
  | empty
  | edit (p : Program) (op : Sync.Mod)
  | meld (p q : Program)
  | ask (p : Program) (what : Query)

def read (q : Query) (s : Contents) : Bag × Contents :=
  match q with
  | .findMin => ((cut s.live 1).deleted, s)
  | .reveal => (s.deleted, ⟨s.live, []⟩)

def exactState : Program → Contents
  | .empty => ⟨[],[]⟩
  | .edit p op => step (exactState p) op
  | .meld p q => join (exactState p) (exactState q)
  | .ask p q => (read q (exactState p)).2

def reports : Program → List Bag
  | .empty => []
  | .edit p _ => reports p
  | .meld p q => reports p ++ reports q
  | .ask p q => reports p ++ [(read q (exactState p)).1]

def fresh (t : Two.Tree) : Contents :=
  let b := TwoHeap.reference id t
  ⟨b.live,b.rejected⟩

def extend (t : Two.Tree) : Sync.Mod → Two.Tree
  | .ins x => .batch t [x] 0 0
  | .pop => .batch t [] 1 0

theorem extend_ok (t : Two.Tree) (op : Sync.Mod) :
    Same (fresh (extend t op)) (step (fresh t) op) := by
  cases op with
  | ins x =>
    simp [fresh,extend,TwoHeap.reference,TwoHeap.step,step,Same]
    exact (List.mergeSort_perm _ _).trans List.perm_append_comm
  | pop =>
    simp [fresh,extend,TwoHeap.reference,TwoHeap.step,step,Same,TwoHeap.sorted,cut]
    exact ⟨by rw [List.take_of_length_le (by simp)], List.perm_append_comm⟩

private theorem cut_ok {xs ys : Bag} (p : xs.Perm ys) (k : Nat) :
    Same (cut xs k) (cut ys k) := by
  constructor <;> apply perm_of_low <;> intro t
  · rw [(low_cut _ _ _).1,(low_cut _ _ _).1,low_perm p]
  · rw [(low_cut _ _ _).2,(low_cut _ _ _).2,low_perm p]

theorem step_ok {s t : Contents} (h : Same s t) (op : Sync.Mod) :
    Same (step s op) (step t op) := by
  cases op with
  | ins x => exact ⟨h.1.cons _,h.2⟩
  | pop => exact ⟨(cut_ok h.1 1).1, (cut_ok h.1 1).2.append h.2⟩

theorem read_ok {s t : Contents} (h : Same s t) (q : Query) :
    (read q s).1.Perm (read q t).1 ∧ Same (read q s).2 (read q t).2 := by
  cases q with
  | findMin => exact ⟨(cut_ok h.1 1).2,h⟩
  | reveal => exact ⟨h.2,h.1,.refl _⟩

theorem chain {a b c : Contents} (x : Same a b) (y : Same b c) : Same a c :=
  ⟨x.1.trans y.1,x.2.trans y.2⟩

theorem together {a b c d : Contents} (x : Same a b) (y : Same c d) :
    Same (join a c) (join b d) := ⟨x.1.append y.1,x.2.append y.2⟩

inductive Buffer where
  | newTree (t : Two.Tree)
  | path (s : Contents) (ops : Ops)

def meaning : Buffer → Contents
  | .newTree t => fresh t
  | .path s ops => ops.foldl step s

def add : Buffer → Sync.Mod → Buffer
  | .newTree t, op => .newTree (extend t op)
  | .path s ops, op => .path s (ops ++ [op])

noncomputable def flush : Buffer → Contents
  | .newTree t => fresh t
  | .path s ops =>
    finish s (synchronise Decision.evaluate cut s.live ops) []

private theorem carry (ops : Ops) (s : Contents) (extra : Bag) :
    ops.foldl step ⟨s.live,s.deleted ++ extra⟩ =
      ⟨(ops.foldl step s).live,(ops.foldl step s).deleted ++ extra⟩ := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.foldl_cons]
    rw [← ih (step s op)]
    cases op <;> simp [step,List.append_assoc]

theorem flush_ok (a : Buffer) : Same (flush a) (meaning a) := by
  cases a with
  | newTree => exact same_refl _
  | path s ops =>
    have h := sync_correct (batch:=cut) Decision.evaluate_correct
      (fun _ _ _ => same_refl _) s.live ops
    have e := carry ops ⟨s.live,[]⟩ s.deleted
    simp only [List.nil_append] at e
    rw [meaning,e]
    exact ⟨h.1,by simpa [flush,finish,run] using h.2.append_right s.deleted⟩

def attach (s : Contents) (ops : Ops) (t : Two.Tree) : Buffer :=
  .path ⟨s.live,s.deleted ++ (fresh t).deleted⟩
    (ops ++ (fresh t).live.map Sync.Mod.ins)

noncomputable def combine : Buffer → Buffer → Buffer
  | .newTree a, .newTree b => .newTree (.join a b)
  | .path s ops, .newTree t | .newTree t, .path s ops => attach s ops t
  | .path s ops, .path t more =>
      .path (join (flush (.path s ops)) (flush (.path t more))) []

private theorem push (xs : Bag) (s : Contents) :
    Same ((xs.map Sync.Mod.ins).foldl step s) ⟨s.live ++ xs,s.deleted⟩ := by
  induction xs generalizing s with
  | nil => simp [Same]
  | cons x xs ih =>
    specialize ih (step s (.ins x))
    refine ⟨ih.1.trans ?_,ih.2⟩
    simp only [step,List.cons_append]
    exact List.perm_middle.symm

theorem attach_ok (s : Contents) (ops : Ops) (t : Two.Tree) :
    Same (meaning (attach s ops t)) (join (ops.foldl step s) (fresh t)) := by
  rw [attach,meaning,List.foldl_append,carry]
  exact push _ _

theorem combine_ok (a b : Buffer) :
    Same (meaning (combine a b)) (join (meaning a) (meaning b)) := by
  cases a <;> cases b
  · exact same_refl _
  · exact chain (attach_ok ..) ⟨List.perm_append_comm,List.perm_append_comm⟩
  · exact attach_ok ..
  · exact together (flush_ok _) (flush_ok _)

noncomputable def build : Program → Buffer
  | .empty => .newTree .nil
  | .edit p op => add (build p) op
  | .meld p q => combine (build p) (build q)
  | .ask p q => .path (read q (flush (build p))).2 []

noncomputable def emitted : Program → List Bag
  | .empty => []
  | .edit p _ => emitted p
  | .meld p q => emitted p ++ emitted q
  | .ask p q => emitted p ++ [(read q (flush (build p))).1]

private theorem append {a b c d : List Bag} (x : SameReports a b) (y : SameReports c d) :
    SameReports (a++c) (b++d) := by
  induction x with
  | nil => exact y
  | cons p _ ih => exact .cons p ih

theorem correct (p : Program) :
    Same (meaning (build p)) (exactState p) ∧ SameReports (emitted p) (reports p) := by
  induction p with
  | empty => exact ⟨same_refl _,.nil⟩
  | edit p op ih =>
    refine ⟨chain ?_ (step_ok ih.1 op),ih.2⟩
    rw [build]
    cases build p with
    | newTree => exact extend_ok ..
    | path => simp [add,meaning,Same]
  | meld p q a b =>
    exact ⟨chain (combine_ok ..) (together a.1 b.1),append a.2 b.2⟩
  | ask p q ih =>
    have a := read_ok (chain (flush_ok _) ih.1) q
    exact ⟨a.2,append ih.2 (.cons a.1 .nil)⟩

/-- Refinement of the abstract cut used in flush by the rank sweep. -/
theorem realise (s : Contents) (ops : Ops) {rs : List Sweep.Layer}
    (lay : Decision.Layout (s.live ++ (Decision.evaluate ops).deleted) rs) :
    let b := delta s.live.length ops
    let out := Decision.remove rs b
    Same (finish s ⟨out.live ++ (Decision.evaluate ops).live,out.deleted⟩ [])
      (flush (.path s ops)) := by
  have p := Decision.remove_correct lay (delta s.live.length ops)
  exact ⟨p.1.append_right _,(p.2.append_right []).append_right s.deleted⟩

end LinearMatroid.MeldTrace
