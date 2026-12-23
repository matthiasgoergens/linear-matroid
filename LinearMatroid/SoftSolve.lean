import LinearMatroid.SoftRaised
import LinearMatroid.SoftPlan
import LinearMatroid.SoftDrain
import LinearMatroid.TwoFlat

/-! An alternative solver using a one-ended, insert-then-drain soft
heap. A sparse batch tree is passed directly to the soft heaps. Only
trees with too many batches require the path compression lemma. -/
namespace LinearMatroid.SoftOrder
open Offline hiding size rank
open Two

private def Few (s : Tree) (J : Worlds) :=
  (¬ ∃ w, J w) ∨ ∃ p : Tree, (ids p).Perm (ids s) ∧ 108 * cost p ≤ (ids s).length ∧
    ∀ v, J v → ∀ t, eval (cheap v t) p = eval (cheap v t) s

private theorem compact (s : Tree) (nd : (ids s).Nodup) (big : 1944 < (ids s).length) :
    Can injective (Few s) (1944*(ids s).length) := by
  by_cases few : 108*cost s ≤ (ids s).length
  · exact .leaf (.inr ⟨s,.refl _,few,fun _ _ _ => rfl⟩)
  apply (batch_bound 1944 (by decide) s nd big).bind (m:=0)
  rintro J _ (none|⟨p,_,pe,small,e⟩)
  · exact .leaf (.inl none)
  exact .leaf (.inr ⟨p,pe,by omega,e⟩)

def rate (C : Nat) := 8*(C+1950)

private theorem pay {C n a b : Nat} (shrink : 8*(a+b) ≤ 7*n) :
    rate C*a + rate C*b ≤ 7*(C+1950)*n := by
  have z := Nat.mul_le_mul_left (C+1950) shrink
  rw [Nat.mul_left_comm _ 8,Nat.mul_left_comm _ 7,←Nat.mul_assoc,←Nat.mul_assoc 7,
    Nat.mul_add (8*(C+1950))] at z
  exact z

private def Smaller (C n : Nat) :=
  ∀ r : Tree, (ids r).length < n → (ids r).Nodup → size r = 0 →
    Can injective (Exact r) (rate C*(ids r).length)

private theorem oriented {C : Nat} (oracle : Oracle C) (s : Tree) (nd : (ids s).Nodup)
    (cl : size s = 0) (major : (ids s).length ≤ 2*rank s)
    (ih : Smaller C (ids s).length) :
    Can injective (Exact s) (rate C*(ids s).length) := by
  let n := (ids s).length
  have budget : rate C*n = 1944*n + ((C+4)*n + (7*(C+1950)*n + 2*n)) := by
    simp only [rate,Nat.mul_assoc,Nat.add_mul]; omega
  by_cases short : n ≤ 1944
  · refine ((queryBound 1944 injective (ids s) (fun _ h => h) (by change n ≤ _; omega)).bind
      (m:=0) (target:=Exact s) ?_).mono (by unfold n at *; omega)
    intro K _ known
    by_cases ex : ∃ v, K v
    · obtain ⟨v,hv⟩ := ex
      exact .leaf ⟨fun x => decide (hit v s x),fun w hw x hx =>
        decide_eq_true_iff.trans (hit_agree (known v w hv hw) hx)⟩
    · exact vacuous ex
  rw [budget]
  apply (compact s nd (Nat.lt_of_not_ge short)).bind
  rintro J safe (none|⟨p,perm,few,agree⟩)
  · exact vacuous none
  by_cases ex : ∃ w, J w
  · obtain ⟨w,hw⟩ := ex
    have eq := all_eval perm (agree w hw)
    have len : (ids p).length = n := perm.length_eq
    have close : size p = 0 := by rw [size,eq]; exact cl
    have orient : (ids p).length ≤ 2*rank p := by rw [len,rank,eq]; exact major
    have pre := pass oracle p (perm.nodup_iff.mpr nd) close orient
      (by rw [len]; exact few) J safe
    rw [len] at pre
    apply pre.bind
    rintro L sl (none|⟨t,ct,nt,sm,scanAfter⟩)
    · exact vacuous none
    have first := reuse (ih t (by omega) nt ct) (fun v hv => safe v (sl v hv))
    refine (first.bind (m:=2*n+(7*(C+1950)*n-rate C*(ids t).length)) (target:=Exact s) ?_).mono ?_
    · intro H sh answer
      have scanQ := scanAfter H sh answer
      rw [len] at scanQ
      apply scanQ.bind
      rintro I si (none|⟨m,correct,bound⟩)
      · exact vacuous none
      have sub : ∀ v, I v → J v := fun v h => sl v (sh v (si v h))
      have inj : ∀ v, I v → injective v := fun v h => safe v (sub v h)
      have cert : ∀ v, I v → ∀ x ∈ ids s, m x = true → hit v s x := by
        intro v hv x hx mx
        have z := correct v hv x (perm.symm.subset hx) mx
        simpa only [hit,agree v (sub v hv)] using z
      by_cases exI : ∃ v, I v
      · obtain ⟨v,hv⟩ := exI
        obtain ⟨r,pr,er,restore⟩ := reduction s m nd (inj v hv) (cert v hv)
        have du := pr.nodup_iff.mpr (nd.filter _)
        rw [(perm.filter (fun x => !(m x))).length_eq,←pr.length_eq] at bound
        have second := reuse (ih r (by change _ < n; omega) du (er.trans cl)) inj
        have ub := pay (C:=C) bound
        refine (second.bind (m:=0) (target:=Exact s) ?_).mono (by omega)
        rintro U su ⟨b,hb⟩
        refine .leaf ⟨fun x => if m x then true else b x,?_⟩
        intro u hu x hx
        have lu := su u hu
        cases e : m x
        · have mem : x ∈ ids r := pr.symm.subset (by simp [hx,e])
          simpa [e] using (hb u hu x mem).trans (restore u (inj u lu) (cert u lu) x e)
        · simp [e,cert u lu x hx e]
      · exact vacuous exI
    · have h := pay (C:=C) (a:=(ids t).length) (b:=0) (n:=n) (by omega)
      omega
  · exact vacuous ex

theorem solve {C : Nat} (oracle : Oracle C) (s : Tree) (nd : (ids s).Nodup)
    (cl : size s = 0) : Can injective (Exact s) (rate C*(ids s).length) := by
  induction s using (measure (fun s => (ids s).length)).wf.induction with
  | h s ih =>
    by_cases major : (ids s).length ≤ 2*rank s
    · exact oriented oracle s nd cl major ih
    have h := rank_dual s cl
    have i : Smaller C (ids (dual s)).length := by rw [ids_dual]; exact ih
    have sol := oriented oracle (dual s) (by simpa) (by simpa) (by rw [ids_dual]; omega) i
    exact pull_dual nd cl (fun _ h => h) (by simpa using sol)

open Decision
theorem heap {C : Nat} (oracle : Oracle C) (s : Tree) (nd : (ids s).Nodup) :
    ∃ l h, localTo (ids s) l ∧ localTo (ids s) h ∧ depth l + depth h ≤ 2*rate C*(ids s).length ∧
      ∀ w, TwoHeap.Answers s (encode (ids s) w) (execute w l) (execute w h) :=
  TwoHeap.of_solver _ (solve oracle) s nd

theorem quotas {C : Nat} (oracle : Oracle C) (xs : IDs) (rs : List TwoFamily.Rule)
    (k : Nat) (nd : xs.Nodup) (lam : TwoFamily.Laminar xs rs)
    (feasible : TwoFamily.Attainable xs rs k) :
    ∃ c, localTo xs c ∧ depth c ≤ rate C*xs.length ∧
      ∀ w, TwoFamily.Best xs rs k w (execute w c) :=
  TwoFamily.of_solver _ (solve oracle) xs rs k nd lam feasible

theorem staticOracle : Oracle 4194304 := static_drain

/-- Any conventional static soft heap with first-corruption notifications
and the simultaneous error bound can be used as the oracle. -/
theorem from_corrupt {C : Nat} (h : ∀ (xs : IDs) (K : Worlds), xs.Nodup →
    (∀ w, K w → injective w) →
    Can K (fun J => ∃ reports, ∀ w, J w → CorruptDrain w (xs.length/64) xs w reports)
      (C*xs.length)) : Oracle C := by
  intro xs K nd safe
  apply (h xs K nd safe).bind (m:=0)
  rintro J sub ⟨rs,d⟩
  exact .leaf ⟨rs,fun w hw => (d w hw).drain nd (safe w (sub w hw))⟩

theorem raisedOracle : Oracle 4194305 := from_corrupt raised_drain

theorem raised_heap (s : Tree) (nd : (ids s).Nodup) :
    ∃ l h, localTo (ids s) l ∧ localTo (ids s) h ∧ depth l + depth h ≤ 67140080*(ids s).length ∧
      ∀ w, TwoHeap.Answers s (encode (ids s) w) (execute w l) (execute w h) :=
  heap raisedOracle s nd

theorem raised_quotas (xs : IDs) (rs : List TwoFamily.Rule)
    (k : Nat) (nd : xs.Nodup) (lam : TwoFamily.Laminar xs rs)
    (feasible : TwoFamily.Attainable xs rs k) :
    ∃ c, localTo xs c ∧ depth c ≤ 33570040*xs.length ∧
      ∀ w, TwoFamily.Best xs rs k w (execute w c) :=
  quotas raisedOracle xs rs k nd lam feasible

end LinearMatroid.SoftOrder
