import LinearMatroid.TwoBatch
import LinearMatroid.TwoEightPlan

/-! Iterated one-sided sampling. Never reorient the sample. Its *partial*
answer suffices because the certificate implication is pointwise. -/
namespace LinearMatroid.Two.Descent
open Offline

abbrev n (s : Tree) := (ids s).length

theorem shrink {B m h t : Nat} (big : 2048 ≤ B)
    (few : B*h ≤ 18*m) (small : 8*t ≤ m + 7*h) :
    4*t ≤ m ∧ 2304*t + 252*m ≤ 576*m := by
  have := Nat.mul_le_mul_right h big
  omega

theorem account {B m h t d e a b : Nat} (big : 2048 ≤ B)
    (few : B*h ≤ 18*m) (small : 8*t ≤ m + 7*h)
    (down : d ≤ 8*e + 7*h) (up : 8*b ≤ a + 7*h)
    (ih : (2*B)*e ≤ (2*B)*b + 576*t) :
    B*d ≤ B*a + 576*m := by
  have := (shrink big few small).2
  have l := Nat.mul_le_mul_left B down
  have r := Nat.mul_le_mul_left B up
  simp only [Nat.mul_add,Nat.mul_left_comm B 8,Nat.mul_left_comm B 7,Nat.mul_assoc] at l r ih
  omega

private theorem cube {B m t : Nat} (h : 4*t ≤ m) :
    (2*B)^2*t ≤ B^2*m := by
  have r := Nat.mul_le_mul_left (B^2) h
  rw [Nat.mul_left_comm] at r
  rw [Nat.mul_pow,Nat.mul_assoc]
  exact r

def mask (xs : IDs) : Test := fun x => decide (x ∈ xs)

private theorem mask_count {xs ys : IDs} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.countP (mask xs) := by
  rw [List.countP_eq_length_filter]
  exact nd.length_le_of_subset (fun x h => List.mem_filter.mpr ⟨sub h,by simp [mask,h]⟩)

/-- A single chain of sampled trees ending with a known order on u.
J records the comparisons known at the batching stage. -/
inductive Chain : Nat → Tree → Worlds → Test → Tree → Prop where
  | stop {B s K a} (short : n s ≤ B) (known : Known K (ids s))
      (ans : ∀ w, K w → ∀ x ∈ ids s, a x = true ↔ hit w s x) :
      Chain B s K a s
  | step {B s p t u K J a pick} (big : 2048 ≤ B) (sub : ∀ w, K w → J w)
      (perm : (ids p).Perm (ids s)) (few : B*cost p ≤ 18*n s)
      (eq : ∀ w, J w → ∀ i, eval (cheap w i) p = eval (cheap w i) s)
      (plan : Eight.Plan J p t pick (cost p) (cost p))
      (child : Chain (2*B) t K a u) :
      Chain B s K (mask (pick a)) u

theorem bounds {B s K a u} (path : Chain B s K a u) (nd : (ids s).Nodup)
    {w} (hw : K w) (inj : injective w) :
    Known K (ids u) ∧ (ids u) ⊆ (ids s) ∧ (n u)^3 ≤ B^2*n s ∧
    (∀ x ∈ ids s, a x = true → hit w s x) ∧
    B*rank s ≤ B*(ids s).countP a + 576*n s := by
  induction path with
  | @stop B s K a short known ans =>
    refine ⟨known,fun _ h => h,?_,fun x hx => (ans w hw x hx).mp,?_⟩
    · rw [Nat.pow_succ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left short 2)
    · rw [rank_count nd inj (ans w hw)]; omega
  | @step B s p t u K J a pick big sub perm few eq plan child ih =>
    have np := perm.nodup_iff.mpr nd
    obtain ⟨known,inside,vol,safe,loss⟩ := ih (plan.sub.nodup np) hw
    have small : 8*n t ≤ n s + 7*cost p := by
      unfold n; rw [←perm.length_eq]; exact plan.high
    refine ⟨known,fun _ hx => perm.subset (plan.sub.subset (inside hx)),
      Nat.le_trans vol (cube (shrink big few small).1),?_,?_⟩
    · intro x _ mx
      obtain ⟨y,hy,ay,_,guard⟩ := plan.link w (sub w hw) inj a x (of_decide_eq_true mx)
      have h : hit w p x := guard.rejected (safe y hy ay)
      simpa only [hit,eq w (sub w hw)] using h
    · have pop := plan.pops
      rw [rank,all_eval perm (eq w (sub w hw))] at pop
      have inc := mask_count ((plan.part a).nodup np) (List.Subset.trans (plan.part a).subset perm.subset)
      exact account big few small pop (Nat.le_trans (plan.count a) (Nat.add_le_add_right inc _)) loss

end LinearMatroid.Two.Descent

namespace LinearMatroid.Two.Descent
open Offline

def Result (B : Nat) (s : Tree) (K : Worlds) :=
  (¬ ∃ w, K w) ∨ ∃ a u, Chain B s K a u

theorem descend (s : Tree) (nd : (ids s).Nodup) (B : Nat) (big : 2048 ≤ B)
    (K : Worlds) (inj : ∀ w, K w → injective w) :
    Can K (Result B s) (2*(B*n s)) := by
  induction s using (measure n).wf.induction generalizing B K with
  | h s ih =>
    by_cases short : n s ≤ B
    · refine ((queryBound B K (ids s) inj (by unfold n at short; omega)).bind
        (m:=0) (target:=Result B s) ?_).mono (by unfold n; omega)
      intro J sub kn
      by_cases ex : ∃ v, J v
      · obtain ⟨v,hv⟩ := ex
        exact .leaf (.inr ⟨fun x => decide (hit v s x),s,.stop short kn
          (fun w hw x hx => decide_eq_true_iff.trans (hit_agree (kn v w hv hw) hx))⟩)
      exact .leaf (.inl ex)
    have pass := narrow (batch_bound B (by omega) s nd (Nat.lt_of_not_ge short)) (by
      intro J L sub result
      rcases result with empty|⟨p,sort,perm,few,agree⟩
      · exact .inl (fun ⟨w,hw⟩ => empty ⟨w,sub w hw⟩)
      exact .inr ⟨p,sort.weaken sub,perm,few,fun w hw => agree w (sub w hw)⟩) inj
    refine (pass.bind (m:=B*n s) (target:=Result B s) ?_).mono (by unfold n; omega)
    intro J sub batched
    rcases batched with empty|⟨p,sort,perm,few,agree⟩
    · exact .leaf (.inl empty)
    obtain ⟨t,pick,plan⟩ := Eight.build p (perm.nodup_iff.mpr nd) sort
    have f : B*cost p ≤ 18*n s := by unfold n; omega
    have small : 8*n t ≤ n s + 7*cost p := by
      unfold n; rw [←perm.length_eq]; exact plan.high
    have l := (shrink big f small).1
    have lower : n t < n s := by omega
    have child := ih t lower (plan.sub.nodup (perm.nodup_iff.mpr nd)) (2*B)
      (by omega) J (fun w hw => inj w (sub w hw))
    refine (child.bind (m:=0) (target:=Result B s) ?_).mono ?_
    · intro L sl ready
      rcases ready with empty|⟨a,u,path⟩
      · exact .leaf (.inl empty)
      exact .leaf (.inr ⟨_,_,.step big sl perm f agree plan path⟩)
    · have z := Nat.mul_le_mul_left B l
      rw [Nat.mul_left_comm] at z
      rw [Nat.mul_assoc 2 B]
      omega

end LinearMatroid.Two.Descent

namespace LinearMatroid.Two.Descent
open Offline

private theorem counts (xs : IDs) (a : Test) :
    xs.countP a + (xs.filter (fun x => !(a x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : a x <;> simp [e] <;> omega

/-- A terminal sample of at most cube root of 2304² n certifies at least
a quarter of the input. Only the initial orientation matters. -/
theorem quarter (s : Tree) (nd : (ids s).Nodup) (major : n s ≤ 2*rank s) :
    Can injective (fun K => (¬ ∃ w, K w) ∨ ∃ a u,
      Chain 2304 s K a u ∧ (n u)^3 ≤ 2304^2*n s ∧
      4*((ids s).filter (fun x => !(a x))).length ≤ 3*n s ∧
      ∀ w, K w → ∀ x ∈ ids s, a x = true → hit w s x) (4608*n s) := by
  refine ((descend s nd 2304 (by decide) injective (fun _ h => h)).bind (m:=0) ?_).mono (by omega)
  intro K inj res
  by_cases ex : ∃ v, K v
  · obtain ⟨v,hv⟩ := ex
    obtain ⟨a,u,path⟩ := res.resolve_left (fun h => h ⟨v,hv⟩)
    obtain ⟨_,_,cube,_,z⟩ := bounds path nd hv (inj v hv)
    have c := counts (ids s) a
    exact .leaf (.inr ⟨a,u,path,cube,by unfold n at *; omega,
      fun w hw => (bounds path nd hw (inj w hw)).2.2.2.1⟩)
  exact .leaf (.inl ex)

private def Smaller (m : Nat) :=
  ∀ r : Tree, n r < m → (ids r).Nodup → size r = 0 →
    Can injective (Exact r) (18432*n r)

private theorem oriented (s : Tree) (nd : (ids s).Nodup) (cl : size s = 0)
    (major : n s ≤ 2*rank s) (ih : Smaller (n s)) :
    Can injective (Exact s) (18432*n s) := by
  by_cases zero : n s = 0
  · exact .leaf ⟨fun _ => false,fun _ _ _ hx => by
      simp [List.length_eq_zero_iff.mp zero] at hx⟩
  refine ((quarter s nd major).bind (m:=13824*n s) (target:=Exact s) ?_).mono (by omega)
  intro K inj res
  by_cases ex : ∃ v, K v
  · obtain ⟨v,hv⟩ := ex
    obtain ⟨a,u,_,_,vol,cert⟩ := res.resolve_left (fun h => h ⟨v,hv⟩)
    obtain ⟨r,pr,er,restore⟩ := reduction s a nd (inj v hv) (cert v hv)
    have du := pr.nodup_iff.mpr (nd.filter _)
    rw [←pr.length_eq] at vol
    have second := reuse (ih r (by unfold n at *; omega) du (er.trans cl)) inj
    refine (second.bind (m:=0) (target:=Exact s) ?_).mono (by unfold n at *; omega)
    intro H sh residual
    obtain ⟨b,hb⟩ := residual
    refine .leaf ⟨fun x => if a x then true else b x,?_⟩
    intro w hw x hx
    have kw := sh w hw
    cases e : a x
    · have mem : x ∈ ids r := pr.symm.subset (by simp [hx,e])
      simpa [e] using (hb w hw x mem).trans (restore w (inj w kw) (cert w kw) x e)
    · simp [e,cert w kw x hx e]
  exact vacuous ex

/-- One descent and one residual call per round. -/
theorem solve (s : Tree) (nd : (ids s).Nodup) (cl : size s = 0) :
    Can injective (Exact s) (18432*n s) := by
  induction s using (measure n).wf.induction with
  | h s ih =>
    by_cases major : n s ≤ 2*rank s
    · exact oriented s nd cl major ih
    have h := rank_dual s cl
    have i : Smaller (n (dual s)) := by unfold n; rw [ids_dual]; exact ih
    have sol := oriented (dual s) (by simpa) (by simpa)
      (by unfold n at *; rw [ids_dual]; omega) i
    exact pull_dual nd cl (fun _ h => h) (by simpa [n] using sol)

end LinearMatroid.Two.Descent
