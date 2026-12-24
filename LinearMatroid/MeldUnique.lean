import LinearMatroid.MeldLedger

namespace LinearMatroid.MeldTrace
open Sync MeldSync

def arrivals : Sync.Mod → Bag
  | .pop => []
  | .ins x => [x]

def Program.labels : Program → Bag
  | .empty => []
  | .edit p op => p.labels ++ arrivals op
  | .ask p _ => p.labels
  | .meld p q => p.labels ++ q.labels

def Distinct : Buffer → Prop
  | .newTree t => (Two.ids t).Nodup
  | .path s ops => (s.live ++ (Decision.evaluate ops).deleted).Nodup

private theorem once (xs : Bag) : xs.Nodup ↔ ∀ x, xs.count x ≤ 1 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.nodup_cons,ih,← List.count_eq_zero]
    constructor
    · rintro ⟨h,t⟩ x
      by_cases e : y = x
      · subst x; simp [h]
      · simpa [List.count_cons,e] using t x
    · intro h
      have a := h y
      rw [List.count_cons_self] at a
      refine ⟨by omega,fun x => ?_⟩
      have b := h x
      rw [List.count_cons] at b
      omega

/-- Only the old live items and buffered insertions can supply a path task. -/
def available : Buffer → Bag
  | .newTree t => Two.ids t
  | .path s ops => s.live ++ ops.flatMap arrivals

private theorem conservation (s : Contents) (ops : Ops) (x : Nat) :
    (ops.foldl step s).live.count x + (ops.foldl step s).deleted.count x =
      s.live.count x + s.deleted.count x + (ops.flatMap arrivals).count x := by
  induction ops generalizing s with
  | nil => simp
  | cons op ops ih =>
    rw [List.foldl_cons,ih,List.flatMap_cons,List.count_append]
    cases op with
    | ins y => simp [step,arrivals,List.count_cons]; omega
    | pop =>
      have e := congrArg (List.count x) (List.take_append_drop 1 s.live.mergeSort)
      rw [List.count_append,(List.mergeSort_perm _ _).count_eq] at e
      simp only [step,cut,arrivals,List.count_nil,List.count_append]
      omega

private theorem fresh_count (t : Two.Tree) (x : Nat) :
    (fresh t).live.count x ≤ (Two.ids t).count x := by
  have h := (TwoHeap.partition id t).count_eq x
  simp only [TwoHeap.BagIds,List.count_append] at h
  unfold fresh
  dsimp
  omega

private theorem flush_count (a : Buffer) (x : Nat) :
    (flush a).live.count x ≤ (available a).count x := by
  rw [(flush_ok a).1.count_eq]
  cases a with
  | newTree t => exact fresh_count t x
  | path s ops =>
    have h := conservation s ops x
    have d : s.deleted.count x ≤ (ops.foldl step s).deleted.count x := by
      clear h
      induction ops generalizing s with
      | nil => exact .refl
      | cons op ops ih =>
        rw [List.foldl_cons]
        apply Nat.le_trans _ (ih _)
        cases op <;> simp [step]
    simp only [available,meaning,List.count_append]
    omega

private theorem attached (xs : Bag) : (xs.map Sync.Mod.ins).flatMap arrivals = xs := by
  induction xs <;> simp_all [arrivals]

private theorem combine_count (a b : Buffer) (x : Nat) :
    (available (combine a b)).count x ≤ (available a).count x + (available b).count x := by
  cases a with
  | newTree t =>
    have := fresh_count t x
    cases b <;> simp [combine,available,Two.ids,attach,attached] <;> omega
  | path s ops =>
    cases b with
    | newTree t =>
      have := fresh_count t x
      simp [combine,available,attach,attached]
      omega
    | path u more =>
      have a := flush_count (.path s ops) x
      have b := flush_count (.path u more) x
      simp only [combine,available,join,List.flatMap_nil,List.append_nil,List.count_append] at *
      omega

theorem available_count (p : Program) (x : Nat) :
    (available (build p)).count x ≤ p.labels.count x := by
  induction p with
  | empty => exact .refl
  | edit p op ih =>
    rw [build,Program.labels,List.count_append]
    cases e : build p <;> rw [e] at ih <;> cases op <;>
      simp [add,available,extend,Two.ids,arrivals] at * <;> omega
  | ask p q ih =>
    have := flush_count (build p) x
    cases q <;> simp [build,Program.labels,available,read] <;> omega
  | meld p q ih jh =>
    rw [build,Program.labels,List.count_append]
    exact Nat.le_trans (combine_count _ _ _) (Nat.add_le_add ih jh)

theorem unique_build (p : Program) (nd : p.labels.Nodup) : Distinct (build p) := by
  have h (x : Nat) := Nat.le_trans (available_count p x) ((once _).mp nd x)
  cases e : build p with
  | newTree t => exact (once _).mpr fun x => by simpa only [e,available] using h x
  | path s ops =>
    apply (once _).mpr
    intro x
    rw [List.count_append,(Decision.evaluate_correct ops).2.count_eq]
    have u := h x
    have z := conservation ⟨[],[]⟩ ops x
    simp only [e,available,List.count_append,List.count_nil,run] at *
    omega

theorem unique_tasks (p : Program) (nd : (Program.labels p).Nodup) :
    ∀ a ∈ tasks p, Distinct a := by
  induction p with
  | empty => simp [tasks]
  | edit p op ih =>
    rw [Program.labels,List.nodup_append] at nd
    exact ih nd.1
  | ask p q ih =>
    rw [tasks,List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨ih nd,unique_build p nd⟩
  | meld p q ih jh =>
    rw [Program.labels,List.nodup_append] at nd
    simp only [tasks,List.forall_mem_append]
    refine ⟨⟨ih nd.1,jh nd.2.1⟩,?_⟩
    have a := unique_build p nd.1
    have b := unique_build q nd.2.1
    generalize build p = l at *
    generalize build q = r at *
    cases l <;> cases r <;> simp [atJoin,a,b]

end LinearMatroid.MeldTrace
