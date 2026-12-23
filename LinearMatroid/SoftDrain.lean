import LinearMatroid.SoftOrder
import LinearMatroid.Single

/-! A static first-report soft heap using repeated linear selection.
The entire next block is reported at its first extract. All subsequent
extracts within that block return the empty set. -/
namespace LinearMatroid.SoftOrder
open Offline Decision Quota

private theorem code (K : Worlds) (c : Code) :
    Can K (fun J => ∃ m, ∀ w, J w → execute w c = m) (depth c) := by
  induction c generalizing K with
  | answer m => exact .leaf ⟨m,fun _ _ => rfl⟩
  | ask x y a b ia ib =>
    rw [depth,Nat.add_comm]
    apply Can.ask x y
    · refine ((ia _).bind (m:=0) (target:=fun J => ∃ m, ∀ w, J w →
        execute w (.ask x y a b) = m) ?_).mono (by omega)
      intro J sub ok
      obtain ⟨m,h⟩ := ok
      exact .leaf ⟨m,fun w hw => by rw [execute,ite_eq_left (sub _ hw).2,h w hw]⟩
    · refine ((ib _).bind (m:=0) (target:=fun J => ∃ m, ∀ w, J w →
        execute w (.ask x y a b) = m) ?_).mono (by omega)
      intro J sub ok
      obtain ⟨m,h⟩ := ok
      exact .leaf ⟨m,fun w hw => by rw [execute,ite_eq_right (sub _ hw).2,h w hw]⟩

private theorem separate {w : Weight} {xs l r : IDs} {k : Nat}
    (p : (l++r).Perm xs) (len : r.length = k)
    (h : ∀ t, above t (r.map w) = min k (above t (xs.map w))) :
    ∀ x ∈ l, ∀ y ∈ r, w x ≤ w y := by
  intro x hx y hy
  apply Nat.le_of_not_gt; intro bad
  have m := h (w x)
  rw [← above_perm (p.map w),List.map_append,above_append] at m
  have hi : 0 < above (w x) (l.map w) := by
    rw [above_filter]
    exact List.length_pos_of_mem (a:=x) (by simp [hx])
  have lo : above (w x) (r.map w) < r.length := by
    rw [above,List.length_map]
    have le : 0 < Sync.low (w x) (r.map w) :=
      List.length_pos_of_mem (a:=w y) (by simp [List.mem_map_of_mem (f:=w) hy,bad])
    have := List.length_pos_of_mem hy
    omega
  omega

private theorem select_block (xs : IDs) (K : Worlds) (nd : xs.Nodup) (n : Nat) :
    Can K (fun J => ∃ l r : IDs, (l++r).Perm xs ∧ r.length = xs.length-n ∧
      ∀ w, J w → ∀ x ∈ l, ∀ y ∈ r, w x ≤ w y) (65536*xs.length) := by
  obtain ⟨c,_,d,h⟩ := selection xs (xs.length-n) nd
  refine ((code K c).bind (m:=0) (target:=fun J =>
    ∃ l r : IDs, (l++r).Perm xs ∧ r.length = xs.length-n ∧
      ∀ w, J w → ∀ x ∈ l, ∀ y ∈ r, w x ≤ w y) ?_).mono (by omega)
  intro J sub ok
  apply Can.leaf
  by_cases ex : ∃ w, J w
  · obtain ⟨w,hw⟩ := ex
    obtain ⟨m,g⟩ := ok
    have p := List.perm_append_comm.trans (List.filter_append_perm m xs)
    have len : (xs.filter m).length = xs.length - n := by
      rw [←g w hw]
      exact (h w).1.trans (Nat.min_eq_left (Nat.sub_le _ _))
    refine ⟨_,_,p,len,fun v hv => separate p len ?_⟩
    rw [←g v hv]
    exact (h v).2
  · refine ⟨xs.take n,xs.drop n,by rw [List.take_append_drop],List.length_drop,?_⟩
    intro w hw
    exact (ex ⟨w,hw⟩).elim

private theorem flat_empty (n : Nat) : (List.replicate n ([] : IDs)).flatten = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,ih]

def report (l : IDs) (rs : List IDs) := l :: (List.replicate (l.length-1) [] ++ rs)

private theorem report_flat (l : IDs) (rs : List IDs) :
    (report l rs).flatten = l ++ rs.flatten := by simp [report]

private theorem report_small (l : IDs) (rs : List IDs) {i : Nat}
    (hi : 0 < i) (le : i ≤ l.length) : ((report l rs).take i).flatten = l := by
  cases i with
  | zero => contradiction
  | succ i =>
    have h : i ≤ (List.replicate (l.length-1) ([] : IDs)).length := by simp; omega
    rw [report,List.take_succ_cons,List.take_append_of_le_length h,List.flatten_cons]
    simp [List.take_replicate]

private theorem report_big (l : IDs) (rs : List IDs) {i : Nat}
    (le : l.length < i) (pos : 0 < l.length) :
    ((report l rs).take i).flatten = l ++ (rs.take (i-l.length)).flatten := by
  cases i with
  | zero => omega
  | succ i =>
    have h : (List.replicate (l.length-1) ([] : IDs)).length ≤ i := by simp; omega
    rw [report,List.take_succ_cons,List.take_append,List.take_of_length_le h,
      List.flatten_cons,List.flatten_append,flat_empty,List.nil_append,List.length_replicate,
      show i-(l.length-1) = i+1-l.length by omega]

theorem append_block {l r xs : IDs} {rs : List IDs} {w : Weight} {e : Nat}
    (nd : xs.Nodup) (p : (l++r).Perm xs) (pos : 0 < l.length) (size : l.length ≤ e+1)
    (sep : ∀ x ∈ l, ∀ y ∈ r, w x ≤ w y) (d : Drain r rs w e) :
    Drain xs (report l rs) w e := by
  have len := p.length_eq
  rw [List.length_append] at len
  have dc := (List.nodup_append.mp (p.nodup_iff.mpr nd)).2.1
  have perm : (report l rs).flatten.Perm xs := by
    rw [report_flat]
    exact ((d.perm dc).append_left _).trans p
  refine ⟨?_,perm.nodup_iff.mpr nd,perm.subset,?_,?_⟩
  · simp only [report,List.length_cons,List.length_append,List.length_replicate,d.steps]
    omega
  · obtain ⟨zs,q,sorted,cover⟩ := d.hard
    let left := l.mergeSort (fun i j => decide (w i ≤ w j))
    have pp : left.Perm l := List.mergeSort_perm _ _
    have ll := pp.length_eq
    have sortedL : left.Pairwise (fun x y => w x ≤ w y) :=
      (List.pairwise_mergeSort (le:=fun i j => decide (w i ≤ w j))
        (by intros; simp at *; omega) (by intros; simp; omega) l).imp (by simp)
    refine ⟨left++zs,(pp.append q).trans p,List.pairwise_append.mpr
      ⟨sortedL,sorted,fun x hx y hy => sep x (pp.subset hx) y (q.subset hy)⟩,?_⟩
    intro i hi
    by_cases zero : i = 0
    · simp [zero]
    by_cases le : i ≤ l.length
    · rw [report_small l rs (by omega) le,List.take_append_of_le_length (by omega)]
      exact fun _ hx => pp.subset (List.mem_of_mem_take hx)
    · rw [report_big l rs (by omega) pos,List.take_append,List.take_of_length_le (by omega),ll]
      intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact List.mem_append_left _ (pp.subset h)
      · exact List.mem_append_right _ (cover (i-l.length) (by omega) h)
  · intro i hi
    by_cases zero : i = 0
    · simp [zero]
    by_cases le : i ≤ l.length
    · rw [report_small l rs (by omega) le]
      omega
    · rw [report_big l rs (by omega) pos,List.length_append]
      have := d.excess (i-l.length) (by omega)
      omega

private theorem rounds (e m : Nat) (xs : IDs) (K : Worlds) (nd : xs.Nodup)
    (fit : xs.length ≤ m*(e+1)) :
    Can K (fun J => ∃ reports, ∀ w, J w → Drain xs reports w e)
      (m*(65536*xs.length)) := by
  induction m generalizing xs K with
  | zero =>
    have z : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using fit)
    subst xs
    exact .leaf ⟨[],fun _ _ => exact_drain (e:=e) .nil (.refl []) .nil⟩
  | succ m ih =>
    by_cases z : xs = []
    · subst xs
      exact .leaf ⟨[],fun _ _ => exact_drain (e:=e) .nil (.refl []) .nil⟩
    rw [Nat.succ_mul] at fit ⊢
    rw [Nat.add_comm]
    apply (select_block xs K nd (e+1)).bind
    intro J _ h
    obtain ⟨l,r,p,len,sep⟩ := h
    have dr := (List.nodup_append.mp (p.nodup_iff.mpr nd)).2.1
    have q := p.length_eq
    rw [List.length_append] at q
    have dec : m*(65536*r.length) ≤ m*(65536*xs.length) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    apply ((ih r J dr (by omega)).mono dec).bind (m:=0)
    intro L sub h
    obtain ⟨rs,d⟩ := h
    have nonempty := List.length_pos_iff.mpr z
    exact .leaf ⟨report l rs,fun w hw =>
      append_block nd p (by omega) (by omega) (sep w (sub w hw)) (d w hw)⟩

/-- A concrete 1/64-error static set-valued soft heap using at most
64 exact selection calls. No data-dependent order within a block is needed. -/
theorem static_drain (xs : IDs) (K : Worlds) (nd : xs.Nodup) (_safe : ∀ w, K w → injective w) :
    Can K (fun J => ∃ reports, ∀ w, J w → Drain xs reports w (xs.length/64))
      (4194304*xs.length) := by
  exact (rounds (xs.length/64) 64 xs K nd (by omega)).mono (by omega)

end LinearMatroid.SoftOrder
