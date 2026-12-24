import LinearMatroid.MeldRun

/-! Output volume and a common budget for all remaining queues. -/
namespace LinearMatroid.MeldTrace
open Sync MeldSync MeldForest

theorem cached {s : Contents} {x : Nat} (h : Minimum s.live x) :
    (MeldTrace.read .findMin s).1 = [x] := by
  apply List.perm_singleton.mp
  apply perm_of_low
  intro t
  change low t (cut s.live 1).deleted = _
  rw [(low_cut ..).2,low_cons]
  by_cases lt : x < t
  · have pos : 0 < low t s.live := by
      apply List.length_pos_of_mem (a:=x)
      simp [h.1,lt]
    rw [Nat.min_eq_left pos]; simp [lt,low]
  · rw [low_zero (fun y hy => Nat.le_trans (Nat.le_of_not_gt lt) (h.2 y hy))]
    simp [lt,low]

theorem output_size (p : Program) :
    (reports p).flatten.length + (exactState p).live.length +
      (exactState p).deleted.length ≤ length p := by
  induction p with
  | empty => simp [reports,exactState,length]
  | edit p op ih => cases op <;> simp [-List.length_flatten,reports,exactState,length,step,cut] <;> omega
  | meld p q i j => simp [-List.length_flatten,reports,exactState,length,join]; omega
  | ask p q ih => cases q <;> simp [-List.length_flatten,reports,exactState,length,MeldTrace.read,cut] <;> omega

private theorem out_eq {x y : List Bag} (h : SameReports x y) :
    x.flatten.length = y.flatten.length := by
  induction h with
  | nil => rfl
  | cons p _ ih => simp [-List.length_flatten,p.length_eq,ih]

/-- Count the returned occurrences as well. Omit untouched empty queues,
so each component has at least one operation. -/
inductive Runs : List Program → Nat → Prop where
  | nil : Runs [] 0
  | cons {p ps f c u} (r : Run p f c) (ok : ready (build p) f)
      (a : SameReports (emitted p) (reports p)) (b : Same (meaning (build p)) (exactState p))
      (rest : Runs ps u) :
      Runs (p::ps) (c + length p + ((tasks p).map localSize).sum +
        (emitted p).flatten.length + u)

def observations (p : Program) := (reports p).length

theorem queues (ps : List Program) (h : ∀ p ∈ ps, p.labels.Nodup ∧ 0 < length p) :
    ∃ c, Runs ps c ∧ c ≤ 58201 * (ps.map length).sum +
      16400 * ((ps.map requests).sum * (2 + (ps.map observations).sum.log2)) := by
  induction ps with
  | nil => exact ⟨0,.nil,Nat.zero_le _⟩
  | cons p ps ih =>
    obtain ⟨nd,pos⟩ := h p (by simp)
    obtain ⟨a,b,f,c,r,s,w⟩ := online p nd
    obtain ⟨u,v,z⟩ := ih (fun q m => h q (List.mem_cons_of_mem _ m))
    refine ⟨_,.cons r s a b v,?_⟩
    have i := output_size p
    rw [out_eq a]
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    have m := Nat.mul_le_mul_left (requests p) (Nat.add_le_add_left
      (log_mono (Nat.le_add_right (observations p) (ps.map observations).sum)) 2)
    have n := Nat.mul_le_mul_left (ps.map requests).sum (Nat.add_le_add_left
      (log_mono (Nat.le_add_left (ps.map observations).sum (observations p))) 2)
    change c + _ + _ ≤ _ + 16400 * (requests p * (2 + (observations p).log2)) at w
    omega

end LinearMatroid.MeldTrace
