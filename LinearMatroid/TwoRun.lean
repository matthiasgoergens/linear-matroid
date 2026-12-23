import LinearMatroid.Comparison
import LinearMatroid.Synthesize
import LinearMatroid.FiniteWeights
import LinearMatroid.TwoInvariant
import LinearMatroid.TwoResults

/-! A runnable compiler for small instances. Synthesis depends only on the
operation tree. Execution needs only an oracle and counts its queries. -/
namespace LinearMatroid.TwoRun
open Offline Decision Two TwoHeap Synthesize FiniteWeights

def target (s : Tree) (m : Bool) (v : Weight) : Test :=
  let b := reference (encode (ids s) v) s
  let xs := if m then b.rejected ++ b.live else b.rejected
  fun x => decide (x ∈ xs)

theorem target_hit (s : Tree) (m : Bool) (w : Weight) (x : Nat) :
    target s m w x = true ↔ hit (encode (ids s) w) (finish m s) x := by
  cases m
  · rw [max_hit (strict _ _)]; simp [target]
  · rw [min_hit (strict _ _)]; simp [target]

def budget (s : Tree) := 7776 * (ids s).length

def compileEnd (s : Tree) (m : Bool) : Code :=
  (search (ids s) (target s m) (budget s) (worlds (ids s))).getD (.answer fun _ => false)

private theorem invariant {xs : IDs} {w v : Weight} {c : Code} (loc : localTo xs c)
    (h : ∀ x ∈ xs, ∀ y ∈ xs, w x ≤ w y ↔ v x ≤ v y) :
    execute w c = execute v c := by
  induction c with
  | answer => rfl
  | ask x y a b ia ib =>
    obtain ⟨hx,hy,ha,hb⟩ := loc
    simp only [execute,ia ha,ib hb,h x hx y hy]

theorem compiled (s : Tree) (nd : (ids s).Nodup) (m : Bool) :
    localTo (ids s) (compileEnd s m) ∧ depth (compileEnd s m) ≤ budget s ∧
    ∀ w, ∀ x ∈ ids s, execute w (compileEnd s m) x = true ↔
      hit (encode (ids s) w) (finish m s) x := by
  have p := Two.solve (finish m s) (by simpa) (finish_size _ _)
  unfold Exact at p
  rw [finish_ids] at p
  obtain ⟨c,l,d,r⟩ := realize (xs:=ids s)
    (R:=fun v a => ∀ x ∈ ids s, a x = true ↔ hit v (finish m s) x) p
  have fit : Fits (ids s) (target s m) (worlds (ids s)) c := by
    intro w _ x hx
    exact Bool.eq_iff_iff.mpr ((r w (strict _ _) x hx).trans (target_hit s m w x).symm)
  have ok := complete l d fit
  unfold compileEnd
  cases e : search (ids s) (target s m) (budget s) (worlds (ids s)) with
  | none => exact (ok e).elim
  | some t =>
    obtain ⟨loc,cost,good⟩ := sound e
    refine ⟨loc,cost,?_⟩
    intro w x hx
    obtain ⟨v,hv,same⟩ := covers (ids s) w
    change execute w t x = true ↔ _
    rw [invariant loc same,good v hv x hx,← target_hit]
    unfold target
    rw [reference_congr s w v same]

def counted (w : Weight) := Comparison.run (fun x y => decide (w x ≤ w y))

theorem counted_spec (w : Weight) (c : Code) :
    (counted w c).1 ≤ depth c ∧ (counted w c).2 = execute w c := by
  refine ⟨Comparison.bound _ _,?_⟩
  unfold counted
  induction c with
  | answer => rfl
  | ask x y l r il ir =>
    simp only [Comparison.run,execute,decide_eq_true_eq]
    split <;> assumption

structure Program where
  low : Code
  high : Code

def build (s : Tree) : Program := ⟨compileEnd s true,compileEnd s false⟩

structure Result where
  comparisons : Nat
  rejected : IDs
  live : IDs
  accepted : IDs
  deriving Repr

def query (xs : IDs) (p : Program) (le : Comparison.Oracle) : Result :=
  let l := Comparison.run le p.low
  let h := Comparison.run le p.high
  ⟨l.1 + h.1, xs.filter h.2, xs.filter (fun x => l.2 x && !h.2 x),
    xs.filter (fun x => !l.2 x)⟩

def run (xs : IDs) (p : Program) (w : Weight) : Result :=
  query xs p (fun x y => decide (w x ≤ w y))

/-- Every numeric representation of the oracle gives the same three
sets. Such a representation always exists for a weak order. -/
theorem query_correct (s : Tree) (nd : (ids s).Nodup) (le : Comparison.Oracle)
    (w : Weight) (rep : Comparison.Represents (ids s) le w) :
    let out := query (ids s) (build s) le
    let spec := reference (encode (ids s) w) s
    out.comparisons ≤ 15552 * (ids s).length ∧
    ∀ x ∈ ids s, (x ∈ out.rejected ↔ x ∈ spec.rejected) ∧
      (x ∈ out.live ↔ x ∈ spec.live) ∧ (x ∈ out.accepted ↔ x ∈ spec.accepted) := by
  obtain ⟨ll,dl,hl⟩ := compiled s nd true
  obtain ⟨lh,dh,hh⟩ := compiled s nd false
  have cl := Comparison.bound le (compileEnd s true)
  have ch := Comparison.bound le (compileEnd s false)
  constructor
  · simp only [query,build]
    unfold budget at dl dh
    omega
  intro x hx
  obtain ⟨r,a,b⟩ := recover nd (strict _ _) (hl w) (hh w) x hx
  simp only [query,build,Comparison.simulate ll rep,Comparison.simulate lh rep,
    List.mem_filter,hx,true_and,Bool.and_eq_true,Bool.not_eq_true']
  exact ⟨r,b,a⟩

theorem correct (s : Tree) (nd : (ids s).Nodup) (w : Weight) :
    let out := run (ids s) (build s) w
    let spec := reference (encode (ids s) w) s
    out.comparisons ≤ 15552 * (ids s).length ∧
    ∀ x ∈ ids s, (x ∈ out.rejected ↔ x ∈ spec.rejected) ∧
      (x ∈ out.live ↔ x ∈ spec.live) ∧ (x ∈ out.accepted ↔ x ∈ spec.accepted) := by
  exact query_correct s nd _ w (fun _ _ _ _ => decide_eq_true_iff)

end LinearMatroid.TwoRun
