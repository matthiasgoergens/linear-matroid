import LinearMatroid.TwoDelete
import LinearMatroid.TwoDual
import LinearMatroid.TwoSample
import LinearMatroid.TwoLocal

/-! Comparison induction for a closed double-ended heap. The only
algorithmic input is the batching theorem. The sample runs first and its
answer determines the residual tree. The residual is taken on the original
instance, even though its certificates were computed on the batched one. -/
namespace LinearMatroid.Two
open Offline

def Batching : Prop :=
  ∀ s : Tree, (ids s).Nodup → 972 < (ids s).length →
    Can injective (fun J => ¬ (∃ w, J w) ∨ ∃ p : Tree,
      Sorted J p ∧ (ids p).Perm (ids s) ∧ 54*cost p ≤ (ids s).length ∧
      ∀ v, J v → ∀ t, eval (cheap v t) p = eval (cheap v t) s)
      (972*(ids s).length)

private theorem vacuous {K : Worlds} {s : Tree} {n : Nat} (h : ¬ ∃ v, K v) :
    Can K (Exact s) n :=
  .leaf ⟨fun _ => false,fun v hv => (h ⟨v,hv⟩).elim⟩

private theorem narrow {P K : Worlds} {goal : Target} {n : Nat}
    (h : Can P goal n)
    (res : ∀ J L : Worlds, (∀ v, J v → L v) → goal L → goal J)
    (sub : ∀ v, K v → P v) : Can K goal n := by
  induction h generalizing K with
  | leaf e => exact .leaf (res _ _ sub e)
  | ask x y _ _ il ir =>
    apply Can.ask x y
    · exact il res (fun v hv => ⟨sub v hv.1,hv.2⟩)
    · exact ir res (fun v hv => ⟨sub v hv.1,hv.2⟩)

private theorem reuse {P K : Worlds} {s : Tree} {n : Nat}
    (h : Can P (Exact s) n) (sub : ∀ v, K v → P v) : Can K (Exact s) n :=
  narrow h (fun _ _ e ⟨a,f⟩ => ⟨a,fun v hv => f v (e v hv)⟩) sub

private theorem all_eval {p s : Tree} {v : Weight}
    (perm : (ids p).Perm (ids s))
    (eq : ∀ t, eval (cheap v t) p = eval (cheap v t) s) :
    eval all p = eval all s := by
  obtain ⟨t,ht⟩ : ∃ t, ∀ x ∈ ids s, v x < t := by
    generalize ids s = xs
    induction xs with
    | nil => exact ⟨0, by simp⟩
    | cons a xs ih =>
      obtain ⟨b,hb⟩ := ih
      refine ⟨b+v a+1,fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl|hx
      · omega
      · have := hb x hx; omega
  have hs : ∀ x ∈ ids s, cheap v t x = all x := fun x hx => decide_eq_true (ht x hx)
  exact (eq_on (s:=p) (f:=cheap v t) (g:=all) (fun x hx => hs x (perm.subset hx))).symm.trans
    ((eq t).trans (eq_on hs))

private def Smaller (n : Nat) :=
  ∀ r : Tree, (ids r).length < n → (ids r).Nodup → size r = 0 →
    Can injective (Exact r) (7776*(ids r).length)

private theorem oriented (batching : Batching) (s : Tree) (nd : (ids s).Nodup)
    (cl : size s = 0) (major : (ids s).length ≤ 2*rank s) (ih : Smaller (ids s).length) :
    Can injective (Exact s) (7776*(ids s).length) := by
  by_cases short : (ids s).length ≤ 972
  · refine ((queryBound 972 injective (ids s) (fun _ h => h) (by omega)).bind (m:=0)
      (target:=Exact s) ?_).mono (by omega)
    intro K _ known
    by_cases ex : ∃ v, K v
    · obtain ⟨v,hv⟩ := ex
      exact .leaf ⟨fun x => decide (hit v s x),fun w hw x hx =>
        decide_eq_true_iff.trans (hit_agree (known v w hv hw) hx)⟩
    · exact vacuous ex
  refine ((batching s nd (by omega)).bind (m:=6804*(ids s).length)
    (target:=Exact s) ?_).mono (by omega)
  intro J safe batched
  by_cases ex : ∃ w, J w
  · obtain ⟨w,hw⟩ := ex
    obtain ⟨p,sort,perm,few,agree⟩ := batched.resolve_left (fun h => h ⟨w,hw⟩)
    have eq := all_eval perm (agree w hw)
    have len := perm.length_eq
    have ndp := perm.nodup_iff.mpr nd
    have close : size p = 0 := by rw [size,eq]; exact cl
    have orient : (ids p).length ≤ 2*rank p := by rw [len,rank,eq]; exact major
    obtain ⟨t,mark,ct,nt,small,pass⟩ := sample_pass_bounded ndp close orient
      (by omega) sort
    have first := reuse (ih t (by omega) nt ct) safe
    refine (first.bind (m:=6804*(ids s).length-7776*(ids t).length)
      (target:=Exact s) ?_).mono (by omega)
    intro L sl sample
    obtain ⟨a,ans⟩ := sample
    have inj : ∀ v, L v → injective v := fun v hv => safe v (sl v hv)
    have cert : ∀ v, L v → ∀ x ∈ ids s, mark a x = true → hit v s x := by
      intro v hv x hx mx
      have z := (pass v (sl v hv) (inj v hv) a (ans v hv)).1 x (perm.symm.subset hx) mx
      simpa only [hit,agree v (sl v hv)] using z
    by_cases exL : ∃ v, L v
    · obtain ⟨v,hv⟩ := exL
      obtain ⟨r,pr,er,restore⟩ := reduction s (mark a) nd (inj v hv) (cert v hv)
      have du := pr.nodup_iff.mpr (nd.filter _)
      have bound := (pass v (sl v hv) (inj v hv) a (ans v hv)).2
      rw [len,(perm.filter (fun x => !(mark a x))).length_eq,←pr.length_eq] at bound
      have second := reuse (ih r (by omega) du (er.trans cl)) inj
      refine (second.bind (m:=0) (target:=Exact s) ?_).mono (by omega)
      intro H sh residual
      obtain ⟨b,hb⟩ := residual
      refine .leaf ⟨fun x => if mark a x then true else b x,?_⟩
      intro u hu x hx
      have lu := sh u hu
      cases e : mark a x
      · have mem : x ∈ ids r := pr.symm.subset (by simp [hx,e])
        simpa [e] using (hb u hu x mem).trans (restore u (inj u lu) (cert u lu) x e)
      · simp [e,cert u lu x hx e]
    · exact vacuous exL
  · exact vacuous ex

theorem solve_of_batch (batching : Batching) (s : Tree)
    (nd : (ids s).Nodup) (cl : size s = 0) :
    Can injective (Exact s) (7776*(ids s).length) := by
  induction s using (measure (fun s => (ids s).length)).wf.induction with
  | h s ih =>
    by_cases major : (ids s).length ≤ 2*rank s
    · exact oriented batching s nd cl major ih
    have h := rank_dual s cl
    have i : Smaller (ids (dual s)).length := by rw [ids_dual]; exact ih
    have solve := oriented batching (dual s) (by simpa) (by simpa) (by rw [ids_dual]; omega) i
    exact pull_dual nd cl (fun _ h => h) (by simpa using solve)

end LinearMatroid.Two
