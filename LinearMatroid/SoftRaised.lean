import LinearMatroid.SoftCorruption
import LinearMatroid.SoftDrain
import LinearMatroid.SoftMark

/-! A static raised-key implementation. Partition off the smallest
e+1 items or the remaining input if smaller. Raise all their priorities
to the maximum in that block. Remove this maximum first, and then
remove the other block members (tied with each other) in any order. -/
namespace LinearMatroid.SoftOrder
open Offline

def raised (w : Weight) (z : Nat) (l : IDs) : Weight := fun x => if x ∈ l then w z else w x

variable {l r xs : IDs} {rs : List IDs} {w : Weight} {e z : Nat}

private theorem remaining (sep : ∀ y ∈ r, w z ≤ w y)
    (low : ∀ y ∈ l, w y < w z) :
    clean w (raised w z l) (l++r) = r := by
  have left : l.filter (fun x => decide (raised w z l x = w x)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp [raised,hx,Nat.ne_of_gt (low x hx)]
  have right : r.filter (fun x => decide (raised w z l x = w x)) = r := by
    rw [List.filter_eq_self]
    intro x hx
    have h : x ∉ l := fun q => Nat.not_le_of_gt (low x q) (sep x hx)
    simp [raised,h]
  rw [clean,List.filter_append,left,right,List.nil_append]

private theorem bound_left (sep : ∀ y ∈ r, w z ≤ w y)
    (lo : ∀ y ∈ l, w y < w z) (n : l.length ≤ e) :
    (l++r).length ≤ (clean w (raised w z l) (l++r)).length + e := by
  rw [remaining sep lo,List.length_append]; omega

private theorem drain_ties (d : CorruptDrain w e r w rs)
    (sep : ∀ y ∈ r, w z ≤ w y) (low : ∀ y ∈ l, w y < w z)
    (nd : l.Nodup) (n : l.length ≤ e) :
    CorruptDrain w e (l++r) (raised w z l) (List.replicate l.length [] ++ rs) := by
  induction l with
  | nil =>
    have e : raised w z [] = w := by funext y; simp [raised]
    simpa [e]
  | cons x l ih =>
    obtain ⟨ne,dl⟩ := List.nodup_cons.mp nd
    have lo : ∀ y ∈ l, w y < w z := fun y hy => low y (.tail _ hy)
    have len : l.length ≤ e := Nat.le_trans (Nat.le_succ _) n
    rw [List.length_cons,List.replicate_succ,List.cons_append]
    refine .step (u:=raised w z (x::l)) (x:=x) (.refl _) (fun _ _ => Nat.le_refl _) ?_ ?_
      (bound_left sep lo len) ?_ (ih lo dl len)
    · intro y hy
      simp only [raised, List.mem_cons, true_or, ite_true]
      split
      · exact Nat.le_refl _
      · exact sep y ((List.mem_append.mp hy).resolve_left (fun h => by
          apply ‹¬ (y = x ∨ y ∈ l)›; exact .inr h))
    · intro y hy
      have d : y ≠ x := by
        rintro rfl
        rcases List.mem_append.mp hy with q|q
        · exact ne q
        · exact Nat.not_le_of_gt (low _ (.head _)) (sep _ q)
      simp [raised,d]
    · rw [remaining sep lo,←List.cons_append,remaining sep low,List.nil_append]

theorem raised_block (d : CorruptDrain w e r w rs)
    (p : (l++r).Perm xs) (nd : xs.Nodup) (inj : injective w)
    (size : l.length ≤ e+1) (sep : ∀ x ∈ l, ∀ y ∈ r, w x ≤ w y)
    (hz : z ∈ l) (great : ∀ x ∈ l, w x ≤ w z) :
    CorruptDrain w e xs w (report l rs) := by
  have q := List.perm_cons_erase hz
  have h := (List.nodup_append.mp (p.nodup_iff.mpr nd)).1
  obtain ⟨nz,dz⟩ := List.nodup_cons.mp (q.nodup_iff.mp h)
  have lo : ∀ y ∈ l.erase z, w y < w z := by
    intro y hy
    have n : w y ≠ w z := fun a => nz (inj y z a ▸ hy)
    exact Nat.lt_of_le_of_ne (great y (List.mem_of_mem_erase hy)) n
  have len := q.length_eq
  rw [List.length_cons] at len
  have le : (l.erase z).length ≤ e := by omega
  rw [report,show l.length-1 = (l.erase z).length by omega]
  refine .step (u:=raised w z l) (x:=z) (ys:=l.erase z ++ r)
    ((q.symm.append_right r).trans p) ?_ ?_ ?_ (bound_left (sep z hz) lo le) ?_
    (drain_ties d (sep z hz) lo dz le)
  · intro y _
    by_cases hy : y ∈ l
    · simpa [raised,hy] using great y hy
    · simp [raised,hy]
  · intro y hy
    rcases List.mem_append.mp hy with a|a
    · simp [raised,hz,List.mem_of_mem_erase a]
    · by_cases g : y ∈ l
      · simp [raised,hz,g]
      · simpa [raised,hz,g] using sep z hz y a
  · intro y hy
    have n : y ≠ z := by
      rintro rfl
      rcases List.mem_append.mp hy with a|a
      · exact nz a
      · exact (List.nodup_append.mp (p.nodup_iff.mpr nd)).2.2 _ hz _ a rfl
    simp [raised,List.mem_erase_of_ne n]
  · rw [remaining (sep z hz) lo]
    have e : clean w w xs = xs := List.filter_eq_self.mpr (by simp)
    rw [e]
    exact p

private theorem choose (l : IDs) (K : Worlds) (pos : 0 < l.length) :
    Can K (fun J => ∃ z ∈ l, ∀ w, J w → ∀ i ∈ l, w i ≤ w z) l.length := by
  match l with
  | [] => contradiction
  | x::ys => exact (greatest x ys K).mono (Nat.le_succ _)

private theorem raised_rounds (e m : Nat) (xs : IDs) (K : Worlds) (nd : xs.Nodup)
    (safe : ∀ w, K w → injective w) (fit : xs.length ≤ m*(e+1)) :
    Can K (fun J => ∃ reports, ∀ w, J w → CorruptDrain w e xs w reports)
      (m*(65536*xs.length)+xs.length) := by
  induction m generalizing xs K with
  | zero =>
    have z : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using fit)
    subst xs
    exact .leaf ⟨[],fun _ _ => .nil _⟩
  | succ m ih =>
    by_cases z : xs = []
    · subst xs
      exact .leaf ⟨[],fun _ _ => .nil _⟩
    rw [Nat.succ_mul] at fit ⊢
    rw [Nat.add_right_comm,Nat.add_comm]
    apply (select_block xs K nd (e+1)).bind
    intro J sub h
    obtain ⟨l,r,p,len,sep⟩ := h
    have dr := (List.nodup_append.mp (p.nodup_iff.mpr nd)).2.1
    have q := p.length_eq
    rw [List.length_append] at q
    have dec : m*(65536*r.length) ≤ m*(65536*xs.length) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    have nonempty := List.length_pos_iff.mpr z
    refine ((choose l J (by omega)).bind (m:=m*(65536*r.length)+r.length)
      (target:=fun H => ∃ reports, ∀ w, H w → CorruptDrain w e xs w reports) ?_).mono (by omega)
    intro L sl best
    obtain ⟨a,ha,top⟩ := best
    have ok : ∀ w, L w → injective w := fun w hw => safe _ (sub _ (sl w hw))
    apply (ih r L dr ok (by omega)).bind (m:=0)
    intro H sh h
    obtain ⟨rs,d⟩ := h
    exact .leaf ⟨report l rs,fun w hw =>
      raised_block (d w hw) p nd (ok _ (sh w hw)) (by omega)
        (sep w (sl w (sh w hw))) ha (top w (sh w hw))⟩

/-- 64 selection rounds suffice for error floor(n/64). The maximum
is found by one scan of the newly separated block in each round,
so the scans cost at most n comparisons in total. -/
theorem raised_drain (xs : IDs) (K : Worlds) (nd : xs.Nodup) (safe : ∀ w, K w → injective w) :
    Can K (fun J => ∃ reports, ∀ w, J w → CorruptDrain w (xs.length/64) xs w reports)
      (4194305*xs.length) := by
  exact (raised_rounds (xs.length/64) 64 xs K nd safe (by omega)).mono (by omega)

end LinearMatroid.SoftOrder
