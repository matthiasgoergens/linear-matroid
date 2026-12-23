import LinearMatroid.TwoWalk
import LinearMatroid.TwoPick
import LinearMatroid.TwoSolve

/-! The elementary recursive algorithm. All executable functions receive
a Boolean comparator on labels. Numeric representations occur only in
the proof or as cached local positions. No decision-tree synthesis. -/
namespace LinearMatroid.Two.Direct
open Offline Comparison

abbrev Solver := Tree → Oracle → Work Test

/-- Return a mask of the minimum pops. Materialise the local result once. -/
def small (s : Tree) (le : Oracle) : Work Test :=
  let sorted := order le (ids s)
  let idx := indexed sorted.val
  let rejected := (TwoHeap.reference idx.lookup s).rejected
  ⟨fun x => decide (x ∈ rejected),sorted.calls⟩

/-- Resolve the sample before pruning the original, unbatched tree. -/
def phase (rec : Solver) (s : Tree) (le : Oracle) : Work Test :=
  if n s ≤ block then small s le else
    let p := batch le s
    let data := sampleData p.val
    let first := rec data.1 le
    let zs := data.2 first.val
    let marked := fun x => decide (x ∈ zs)
    let second := rec (prune s marked) le
    ⟨fun x => marked x || second.val x, p.calls + first.calls + second.calls⟩

/-- Fuel bounds the recursion depth. Zero is reached only for empty
instances when started with at least as much fuel as there are labels. -/
def loop : Nat → Solver
  | 0 => small
  | fuel+1 => fun s le =>
    if n s ≤ 2*rank s then phase (loop fuel) s le else
      let p := phase (loop fuel) (dual s) (fun x y => le y x)
      ⟨fun x => !p.val x,p.calls⟩

def Right (s : Tree) (w : Weight) (p : Work Test) :=
  p.calls ≤ 7776*n s ∧ ∀ x ∈ ids s, p.val x = true ↔ hit w s x

variable {s : Tree} {le : Oracle} {w : Weight}

private theorem small_spec (r : Represents (ids s) le w) (inj : injective w)
    (lim : n s ≤ block) : Right s w (small s le) := by
  obtain ⟨c,a⟩ := local_order (B:=block) r inj (by unfold n at lim; omega)
  simp only [Right,small,indexed_eq]
  refine ⟨by unfold n block at *; omega,fun x hx => ?_⟩
  rw [decide_eq_true_eq,←hit_agree a hx]
  unfold hit
  rw [TwoHeap.evaluation,TwoHeap.evaluation]
  exact (TwoCompile.member (strict _) x _).symm

private def Valid (fuel : Nat) (rec : Solver) :=
  ∀ (s : Tree) (le : Oracle) (w : Weight), n s ≤ fuel → (ids s).Nodup → size s = 0 →
    Represents (ids s) le w → injective w → Right s w (rec s le)

private theorem phase_spec {fuel : Nat} {rec : Solver} (ih : Valid fuel rec)
    (len : n s ≤ fuel+1) (nd : (ids s).Nodup) (cl : size s = 0)
    (r : Represents (ids s) le w) (inj : injective w) (major : n s ≤ 2*rank s) :
    Right s w (phase rec s le) := by
  rw [phase]
  split
  · exact small_spec r inj (by assumption)
  next big =>
    let p := batch le s
    obtain ⟨so,perm,costP,few,agree⟩ := batch_spec nd r inj (Nat.lt_of_not_ge big)
    have eq := all_eval perm agree
    have lp : n p.val = n s := perm.length_eq
    have dp : (ids p.val).Nodup := perm.nodup_iff.mpr nd
    have cp : size p.val = 0 := by rw [size,eq]; exact cl
    have orient : n p.val ≤ 2*rank p.val := by rw [lp,rank,eq]; exact major
    have fewP : 54*cost p.val ≤ n p.val := lp.symm ▸ few
    obtain ⟨ct,nt,smallT,pass⟩ := pick_spec dp cp orient fewP so
    let t := (pick p.val).1
    have sub : ids t ⊆ ids s := (pick_sub dp so).subset.trans perm.subset
    have lt : n t ≤ fuel := by
      change 4*n t ≤ n p.val + 3*cost p.val at smallT
      omega
    let first := rec t le
    have correct₁ : Right t w first := ih t le w lt nt ct
      (fun x hx y hy => r x (sub hx) y (sub hy)) inj
    let m := (pick p.val).2 first.val
    obtain ⟨safe,shrink⟩ := pass w rfl inj _ correct₁.2
    have cert : ∀ x ∈ ids s, m x = true → hit w s x := by
      intro x hx mx
      have z := safe x (perm.symm.subset hx) mx
      simpa only [hit,p,agree] using z
    obtain ⟨pr,sz,restore⟩ := prune_spec s m nd inj cert
    have residual : (ids (prune s m)).Perm ((ids p.val).filter (fun x => !m x)) :=
      pr.trans (perm.symm.filter _)
    have dec : 8*(n t + n (prune s m)) ≤ 7*n s := by
      rw [←lp]
      unfold n
      rw [residual.length_eq]
      exact shrink
    have du := pr.nodup_iff.mpr (nd.filter _)
    have sub' : ids (prune s m) ⊆ ids s := pr.subset.trans List.filter_sublist.subset
    let second := rec (prune s m) le
    have correct₂ : Right (prune s m) w second := ih _ le w (by omega) du (sz.trans cl)
      (fun x hx y hy => r x (sub' hx) y (sub' hy)) inj
    change Right s w ⟨fun x => m x || second.val x, p.calls + first.calls + second.calls⟩
    constructor
    · have b₁ := correct₁.1
      have b₂ := correct₂.1
      change p.calls ≤ 972*n s at costP
      change p.calls + first.calls + second.calls ≤ _
      omega
    intro x hx
    change (m x || second.val x) = true ↔ _
    cases e : m x with
    | true => simp [cert x hx e]
    | false =>
      have mem := pr.symm.subset (List.mem_filter.mpr ⟨hx,by simp [e]⟩)
      simpa using (correct₂.2 x mem).trans (restore w inj cert x e)

private theorem loop_spec (fuel : Nat) : Valid fuel (loop fuel) := by
  induction fuel with
  | zero =>
    intro s le w len _ _ r inj
    exact small_spec r inj (by omega)
  | succ f ih =>
    intro s le w len nd cl r inj
    simp only [loop]
    split
    · exact phase_spec ih len nd cl r inj (by assumption)
    next minor =>
      let v := invert (ids s) w
      have rev : ∀ a ∈ ids s, ∀ b ∈ ids s, v a ≤ v b ↔ w b ≤ w a :=
        fun _ ha _ hb => invert_le w ha hb
      have inv : Represents (ids (dual s)) (fun x y => le y x) v := by
        rw [ids_dual]
        exact fun x hx y hy => (r y hy x hx).trans (rev x hx y hy).symm
      have l : n (dual s) = n s := by simp [n]
      have d := rank_dual s cl
      change rank (dual s) + rank s = n s at d
      obtain ⟨cost,ans⟩ := phase_spec ih (by rw [l]; exact len) (by simpa) (by simpa)
        inv (invert_inj _ inj) (by omega)
      refine ⟨by rw [l] at cost; exact cost,fun x hx => ?_⟩
      have h := ans x (by rwa [ids_dual])
      rw [hit_dual nd cl inj rev hx] at h
      simp only [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,h,Decidable.not_not]

theorem loop_correct (s : Tree) (nd : (ids s).Nodup) (cl : size s = 0)
    (r : Represents (ids s) le w) (inj : injective w) :
    Right s w (loop (n s) s le) :=
  loop_spec _ s le w (Nat.le_refl _) nd cl r inj

end LinearMatroid.Two.Direct
