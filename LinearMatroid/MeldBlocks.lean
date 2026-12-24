import LinearMatroid.MeldLower
import LinearMatroid.Sync

/-! A single-queue operation trace witnessing the block-report lower
bound. Sync uses occurrence ranks as keys. The rank i*b+j names the
item in column i of row j, with zero-based indices. -/
namespace LinearMatroid.MeldBlocks
open Sync MeldLower

def initial (ins : Bag) := Sync.run [] (ins.map Sync.Mod.ins)

def batch (b : Nat) (s : Contents) :=
  (List.replicate b Sync.Mod.pop).foldl Sync.step s

/-- A reveal returns the pending bag and resets it. -/
def reveal (s : Contents) : Bag × Contents := (s.deleted, ⟨s.live,[]⟩)

def state (ins : Bag) (b : Nat) : Nat → Contents
  | 0 => initial ins
  | i+1 => (reveal (batch b (state ins b i))).2

def report (ins : Bag) (b i : Nat) :=
  (reveal (batch b (state ins b i))).1

private theorem low_range (t a n : Nat) :
    low t (List.range' a n) = min n (t-a) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ,low_cons,ih]
    split <;> omega

private theorem inserted (ins : Bag) (s : Contents) :
    (ins.map Sync.Mod.ins).foldl Sync.step s = ⟨ins.reverse ++ s.live,s.deleted⟩ := by
  induction ins generalizing s with
  | nil => cases s; rfl
  | cons x xs ih => simp [ih,step]

private theorem batch_low (b t : Nat) (s : Contents) :
    low t (batch b s).live = low t s.live - b ∧
    low t (batch b s).deleted = low t s.deleted + min b (low t s.live) := by
  induction b generalizing s with
  | zero => simp [batch]
  | succ b ih =>
    have e : batch (b+1) s = batch b (step s .pop) := by
      simp [batch,List.replicate_succ]
    rw [e,(ih _).1,(ih _).2]
    simp only [step,low_app,(low_cut s.live 1 t).1,(low_cut s.live 1 t).2]
    omega

private theorem before {ins : Bag} {k b : Nat} (h : ins.Perm (List.range (k*b))) (i t : Nat) :
    low t (state ins b i).live = min (k*b) t - i*b ∧ (state ins b i).deleted = [] := by
  induction i with
  | zero =>
    simp only [state,initial,Sync.run,inserted,List.append_nil,Nat.zero_mul,Nat.sub_zero]
    rw [low_perm ((List.reverse_perm ins).trans h),List.range_eq_range',low_range]
    simp
  | succ i ih =>
    simp only [state,reveal,(batch_low b t (state ins b i)).1,ih.1,Nat.succ_mul,Nat.sub_sub]
    exact ⟨trivial,trivial⟩

theorem report_perm {ins : Bag} {k b i : Nat} (h : ins.Perm (List.range (k*b))) (hi : i < k) :
    (report ins b i).Perm (List.range' (i*b) b) := by
  apply perm_of_low
  intro t
  have cap := Nat.mul_le_mul_right b hi
  rw [Nat.succ_mul] at cap
  obtain ⟨a,c⟩ := before h i t
  simp only [report,reveal,(batch_low b t (state ins b i)).2,c,low_nil,a,low_range]
  omega

def decode (xs : Rows) (b r : Nat) : Nat × Nat :=
  (r % b, ((xs[r % b]?.getD [])[r / b]?).getD 0)

theorem decode_rank {xs : Rows} {k b i j : Nat} {row : Bag}
    (v : Valid k b xs) (hi : i < k) (hj : xs[j]? = some row) :
    (decode xs b (i*b+j)).1 = j ∧
    row[i]? = some (decode xs b (i*b+j)).2 := by
  obtain ⟨hj',e⟩ := List.getElem?_eq_some_iff.mp hj
  have hjb : j < b := by rwa [← v.1]
  have len := (v.2 row (e ▸ List.getElem_mem hj')).length_eq
  rw [List.length_range] at len
  have ir : i < row.length := by omega
  simp [decode,Nat.mul_comm i b,Nat.mul_add_div (by omega : 0 < b),
    Nat.mod_eq_of_lt hjb,Nat.div_eq_of_lt hjb,hj,List.getElem?_eq_getElem ir]

def observed (xs : Rows) (ins : Bag) (b : Nat) : Report :=
  fun i => (report ins b i).map (decode xs b)

theorem emits {xs : Rows} {ins : Bag} {k b : Nat}
    (v : Valid k b xs) (h : ins.Perm (List.range (k*b))) :
    Emits k xs (observed xs ins b) := by
  intro i hi j row hj x
  rw [observed,List.mem_map]
  constructor
  · rintro ⟨r,hr,e⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_range'.mp ((report_perm h hi).subset hr)
    rw [Nat.one_mul] at e
    have ax : a < xs.length := by rwa [v.1]
    obtain ⟨first,second⟩ := decode_rank v hi (List.getElem?_eq_getElem ax)
    rw [e] at first second
    change j = a at first
    subst a
    have eq := (List.getElem?_eq_some_iff.mp hj).choose_spec
    simpa only [eq] using second
  · intro hx
    have jb : j < b := by rw [← v.1]; exact (List.getElem?_eq_some_iff.mp hj).choose
    obtain ⟨first,second⟩ := decode_rank v hi hj
    exact ⟨i*b+j,(report_perm h hi).symm.subset (List.mem_range'_1.mpr (by omega)),
      Prod.ext first (Option.some.inj (second.symm.trans hx))⟩

/-- The insertion order on labels is independent of the input rows. -/
def label (b t : Nat) := (t%b,t/b)

def rankOf (xs : Rows) (b t : Nat) :=
  (xs[t%b]?.getD []).idxOf (t/b) * b + t%b

def insertions (xs : Rows) (k b : Nat) :=
  (List.range (k*b)).map (rankOf xs b)

theorem fixed_labels {xs : Rows} {k b : Nat} (v : Valid k b xs)
    {t : Nat} (ht : t < k*b) :
    rankOf xs b t < k*b ∧ decode xs b (rankOf xs b t) = label b t := by
  have bp : 0 < b := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) ht)
  have jb := Nat.mod_lt t bp
  have jx : t%b < xs.length := by rwa [v.1]
  let row := xs[t%b]
  have perm : row.Perm (List.range k) := v.2 _ (List.getElem_mem jx)
  have pos : row.idxOf (t/b) < row.length := List.idxOf_lt_length_iff.mpr
    (perm.symm.subset (List.mem_range.mpr ((Nat.div_lt_iff_lt_mul bp).mpr ht)))
  have il : row.idxOf (t/b) < k := by simpa [perm.length_eq] using pos
  have eq : rankOf xs b t = row.idxOf (t/b)*b + t%b := by
    simp [rankOf,List.getElem?_eq_getElem jx,row]
  rw [eq]
  have bound := Nat.mul_le_mul_right b il
  rw [Nat.succ_mul] at bound
  obtain ⟨first,second⟩ := decode_rank v il (List.getElem?_eq_getElem jx)
  change row[row.idxOf (t/b)]? = _ at second
  rw [List.getElem?_eq_getElem pos,List.getElem_idxOf pos] at second
  exact ⟨by omega,Prod.ext first (Option.some.inj second.symm)⟩

theorem insertion_perm {xs : Rows} {k b : Nat} (v : Valid k b xs) :
    (insertions xs k b).Perm (List.range (k*b)) := by
  have nd : (insertions xs k b).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro x y hx hy ne eq
    have h := (fixed_labels v (List.mem_range.mp hx)).2
    rw [eq,(fixed_labels v (List.mem_range.mp hy)).2] at h
    obtain ⟨e,f⟩ := Prod.mk.inj h
    apply ne
    have a := Nat.div_add_mod x b
    rw [←e,←f] at a
    exact a.symm.trans (Nat.div_add_mod y b)
  have sub : insertions xs k b ⊆ List.range (k*b) := by
    intro x hx
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (fixed_labels v (List.mem_range.mp h)).1
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro x
  refine ⟨fun h => sub h,fun h => ?_⟩
  apply Classical.byContradiction
  intro miss
  have d := List.nodup_cons.mpr ⟨miss,nd⟩
  have s : x :: insertions xs k b ⊆ List.range (k*b) := List.cons_subset.mpr ⟨h,sub⟩
  have := d.length_le_of_subset s
  simp [insertions] at this
  omega

/-- Any tree producing the same bags as the single-queue operation trace
obeys the block lower bound, irrespective of within-report ordering. -/
theorem operational {k b : Nat} {t : MeldLower.Tree}
    (correct : ∀ xs, Valid k b xs → ∀ i < k,
      (MeldLower.run xs t i).Perm (observed xs (insertions xs k b) b i)) :
    MeldLower.Correct k b t := by
  intro xs v i hi j row hj x
  rw [(correct xs v i hi).mem_iff]
  exact emits v (insertion_perm v) i hi j row hj x

theorem lower {l b : Nat} {t : MeldLower.Tree}
    (correct : ∀ xs, Valid (2^(l+1)) b xs → ∀ i < 2^(l+1),
      (MeldLower.run xs t i).Perm (observed xs (insertions xs (2^(l+1)) b) b i)) :
    b * 2^(l+1) * l ≤ 2 * MeldLower.depth t :=
  MeldLower.power_two (operational correct)

end LinearMatroid.MeldBlocks
