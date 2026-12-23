import LinearMatroid.SoftOrder

/-! Conventional soft heaps as a source of static first reports.
Original keys are injective. Effective keys can tie, and the chosen
minimum need not be uncorrupted. The number of resident corruptions
is bounded after each extract. No bound on accumulated raises is used. -/
namespace LinearMatroid.SoftOrder
open Offline

def clean (w v : Weight) (xs : IDs) := xs.filter (fun x => decide (v x = w x))

/-- At a step, v is the old effective key map, u the map used to
choose the minimum x, and z the map after extraction. The first
transition can include raises incurred while building the heap.
The batch b reports exactly those previously clean labels which
are no longer clean and present. Its order is arbitrary. -/
inductive CorruptDrain (w : Weight) (e : Nat) : IDs → Weight → List IDs → Prop
  | nil (v : Weight) : CorruptDrain w e [] v []
  | step {xs ys b : IDs} {x : Nat} {v u z : Weight} {rs : List IDs}
      (pop : (x::ys).Perm xs)
      (before : ∀ y ∈ xs, v y ≤ u y)
      (least : ∀ y ∈ ys, u x ≤ u y)
      (after : ∀ y ∈ ys, u y ≤ z y)
      (bound : ys.length ≤ (clean w z ys).length + e)
      (report : (b ++ clean w z ys).Perm (clean w v xs))
      (tail : CorruptDrain w e ys z rs) :
      CorruptDrain w e xs v (b::rs)

variable {xs : IDs} {w v : Weight} {e : Nat} {rs : List IDs}

theorem CorruptDrain.full (d : CorruptDrain w e xs v rs) :
    rs.length = xs.length ∧ rs.flatten.Perm (clean w v xs) := by
  induction d with
  | nil => exact ⟨rfl,.refl _⟩
  | step pop _ _ _ _ report _ ih =>
    rw [List.length_cons,ih.1,←pop.length_eq]
    exact ⟨rfl,(ih.2.append_left _).trans report⟩

private theorem count_mono {f g : Test} {l : IDs} (h : ∀ x ∈ l, f x = true → g x = true) :
    l.countP f ≤ l.countP g := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    specialize ih (fun y hy => h y (.tail _ hy))
    specialize h x (.head _)
    cases a : f x <;> cases b : g x <;> simp [a,b] at h ⊢ <;> omega

/-- The number of effective keys below any threshold falls by at
least one whenever the residual count is positive. At prefix i
the missing reports are the clean survivors, so a survivor's
original rank must exceed i. -/
theorem CorruptDrain.prefix (d : CorruptDrain w e xs v rs)
    (bound : xs.length ≤ (clean w v xs).length + e)
    (i : Nat) (hi : i ≤ xs.length) :
    ∃ rem : IDs, ((rs.take i).flatten ++ rem).Perm (clean w v xs) ∧
      xs.length ≤ i + rem.length + e ∧
      ∀ y ∈ rem, i < xs.countP (cheap v (w y+1)) := by
  induction d generalizing i with
  | nil =>
    have z : i = 0 := by simpa using hi
    subst i
    exact ⟨[],.refl _,by simp,by simp⟩
  | @step xs ys b x v u z rs pop before least after lim report tail ih =>
    have l := pop.length_eq
    rw [List.length_cons] at l
    cases i with
    | zero =>
      refine ⟨clean w v xs,.refl _,by omega,?_⟩
      intro y hy
      obtain ⟨h,f⟩ := List.mem_filter.mp hy
      have eq : v y = w y := of_decide_eq_true f
      rw [List.countP_eq_length_filter]
      exact List.length_pos_of_mem (a:=y) (by simp [cheap,eq,h])
    | succ i =>
      obtain ⟨r,pr,tr,live⟩ := ih lim i (by omega)
      refine ⟨r,?_,by omega,?_⟩
      · rw [List.take_succ_cons,List.flatten_cons,List.append_assoc]
        exact (pr.append_left b).trans report
      intro y hy
      let t := w y + 1
      have c : i < ys.countP (cheap z t) := live y hy
      have lower : ys.countP (cheap z t) ≤ ys.countP (cheap v t) := by
        apply count_mono
        intro j hj
        have := before j (pop.subset (.tail _ hj))
        have := after j hj
        simp [cheap]; omega
      have first : cheap v t x = true := by
        rw [List.countP_eq_length_filter] at c
        obtain ⟨j,hj,zj⟩ := List.length_filter_pos_iff.mp (Nat.lt_of_le_of_lt (Nat.zero_le i) c)
        have := before x (pop.subset (.head _))
        have := least j hj
        have := after j hj
        simp [cheap] at zj ⊢; omega
      change i+1 < xs.countP (cheap v t)
      rw [←pop.countP_eq,List.countP_cons,ite_eq_left first]
      omega

private theorem early {zs : IDs} (sorted : zs.Pairwise (fun x y => w x ≤ w y))
    (nd : zs.Nodup) (inj : injective w) (i : Nat) (x : Nat) (hx : x ∈ zs.take i) :
    zs.countP (cheap w (w x+1)) ≤ i := by
  have p := List.take_append_drop i zs
  rw [←p,List.pairwise_append] at sorted
  rw [←p,List.nodup_append] at nd
  have zero : (zs.drop i).countP (cheap w (w x+1)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro y hy
    have lt := sorted.2.2 _ hx _ hy
    have ne : w x ≠ w y := fun h => nd.2.2 _ hx _ hy (inj _ _ h)
    simp [cheap]; omega
  have h := List.countP_le_length (p:=cheap w (w x+1)) (l:=zs.take i)
  rw [List.length_take] at h
  rw [←p,List.countP_append,zero]
  omega

theorem CorruptDrain.drain (d : CorruptDrain w e xs w rs)
    (nd : xs.Nodup) (inj : injective w) : Drain xs rs w e := by
  have start : clean w w xs = xs := List.filter_eq_self.mpr (by simp)
  have all := d.full
  rw [start] at all
  have pre := d.prefix (by rw [start]; omega)
  rw [start] at pre
  refine ⟨all.1,all.2.nodup_iff.mpr nd,all.2.subset,?_,?_⟩
  · let le := fun x y => decide (w x ≤ w y)
    have p := List.mergeSort_perm xs le
    have s : (xs.mergeSort le).Pairwise (fun x y => w x ≤ w y) :=
      (List.pairwise_mergeSort (le:=le) (by intros; simp [le] at *; omega)
        (by intros; simp [le]; omega) xs).imp (by simp [le])
    refine ⟨_,p,s,?_⟩
    intro i hi x hx
    obtain ⟨r,pr,_,c⟩ := pre i hi
    have m := pr.symm.subset (p.subset (List.mem_of_mem_take hx))
    rcases List.mem_append.mp m with a|a
    · exact a
    have h := early s (p.nodup_iff.mpr nd) inj i x hx
    rw [p.countP_eq] at h
    exact (Nat.not_lt_of_ge h (c x a)).elim
  · intro i hi
    obtain ⟨r,pr,n,_⟩ := pre i hi
    have l := pr.length_eq
    rw [List.length_append] at l
    omega

end LinearMatroid.SoftOrder
