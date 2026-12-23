import LinearMatroid.CheckQuota
import LinearMatroid.Synthesize
import LinearMatroid.FiniteWeights

/-! Uniform, finite compilation from flat upper quotas. Search receives
no input weights. It can choose any common optimum at a leaf, which
matters when different order types permit overlapping sets of answers. -/
namespace LinearMatroid.FamilyRun
open Offline Decision Comparison Synthesize

def cmp (w : Weight) : Oracle := fun x y => decide (w x ≤ w y)

private theorem weak (xs : IDs) (w : Weight) : WeakOrder xs (cmp w) := by
  constructor
  · intro x _ y _
    simpa [cmp] using Nat.le_total (w x) (w y)
  · intro x _ y _ z _
    simp only [cmp,decide_eq_true_eq]
    exact Nat.le_trans

private def task (xs : IDs) (rs : List Family.Rule) : Problem where
  valid w a := Optimal xs (Family.Allows rs) (cmp w) a
  leaf ws := (CheckQuota.masks xs).find? fun a =>
    ws.all fun w => CheckQuota.check xs rs (cmp w) a
  leafSound := by
    intro ws a found w hw
    have yes : (ws.all fun v => CheckQuota.check xs rs (cmp v) a) = true :=
      List.find?_some (a:=a) (p:=fun b => ws.all fun v => CheckQuota.check xs rs (cmp v) b) found
    exact (CheckQuota.check_iff ..).mp (List.all_eq_true.mp yes w hw)
  leafComplete := by
    intro ws a valid no
    obtain ⟨b,hb,e⟩ := CheckQuota.covers xs a
    apply List.find?_eq_none.mp no b hb
    apply List.all_eq_true.mpr
    intro w hw
    rw [CheckQuota.check_iff,Optimal,List.filter_congr e]
    exact valid w hw

def compile (xs : IDs) (rs : List Family.Rule) : Code :=
  (Problem.search xs (task xs rs) (65536*xs.length) (FiniteWeights.worlds xs)).getD
    (.answer fun _ => false)

private theorem agree {xs : IDs} {w v : Weight} {c : Code} (loc : localTo xs c)
    (e : ∀ x ∈ xs, ∀ y ∈ xs, w x ≤ w y ↔ v x ≤ v y) :
    execute w c = execute v c := by
  have rep : Represents xs (cmp w) v := fun x hx y hy =>
    decide_eq_true_iff.trans (e x hx y hy)
  exact (simulate loc (w:=w) (le:=cmp w) (fun _ _ _ _ => decide_eq_true_iff)).symm.trans
    (simulate loc rep)

private theorem above_count (xs : IDs) (w : Weight) (t : Nat) :
    Quota.above t (xs.map w) = xs.countP (fun x => decide (t ≤ w x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,← List.singleton_append,Quota.above_append,ih,List.countP_cons]
    by_cases h : t ≤ w x
    · simp [Quota.above,Sync.low,h,Nat.not_lt.mpr h,Nat.add_comm]
    · simp [Quota.above,Sync.low,h,Nat.lt_of_not_ge h]

theorem correct (xs : IDs) (rs : List Family.Rule) (nd : xs.Nodup)
    (lam : Family.Laminar xs rs) :
    Solves xs (Family.Allows rs) (65536*xs.length) (compile xs rs) ∧
    Scores xs (Family.Allows rs) (compile xs rs) := by
  obtain ⟨c,⟨loc,cost,opt⟩,_⟩ := Comparison.upper xs rs nd lam
  have ok : Problem.search xs (task xs rs) (65536*xs.length) (FiniteWeights.worlds xs) ≠ none := by
    apply Problem.complete loc cost
    intro w _
    have h := (opt (cmp w) (weak xs w)).2
    rw [simulate loc (w:=w) (le:=cmp w) (fun _ _ _ _ => decide_eq_true_iff)] at h
    exact h
  unfold compile
  cases eq : Problem.search xs (task xs rs) (65536*xs.length) (FiniteWeights.worlds xs) with
  | none => exact (ok eq).elim
  | some p =>
    obtain ⟨localP,depthP,valid⟩ := Problem.sound eq
    apply of_numeric localP depthP
    intro w
    obtain ⟨v,hv,e⟩ := FiniteWeights.covers xs w
    rw [agree localP e]
    have h : Optimal xs (Family.Allows rs) (cmp v) (execute v p) := valid v hv
    refine ⟨h.1,fun b hb => ?_⟩
    obtain ⟨card,dom⟩ := h.2 b hb
    have all (t : Nat) : Quota.above t ((xs.filter b).map w) ≤
        Quota.above t ((xs.filter (execute v p)).map w) := by
      rw [above_count,above_count]
      apply dom
      intro x hx y hy
      simp only [cmp,decide_eq_true_eq]
      exact fun a q => Nat.le_trans a ((e x hx y hy).mpr q)
    exact ⟨card,Quota.score_le all,all⟩

end LinearMatroid.FamilyRun
