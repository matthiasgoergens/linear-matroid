import Std

/-!
# The raw synchronisation identity

Keys are occurrence labels in increasing total order (tie-break once).
The specification uses sorting to define taking the least k occurrences.
Correctness also holds for *any* implementation satisfying the corresponding
permutation contract. No complexity claim is made about the specification.
-/
namespace LinearMatroid.Sync

abbrev Bag := List Nat

def low (t : Nat) (l : Bag) := (l.filter (· < t)).length

@[simp] theorem low_nil (t : Nat) : low t [] = 0 := rfl

@[simp] theorem low_app (t : Nat) (l r : Bag) :
    low t (l ++ r) = low t l + low t r := by simp [low]

@[simp] theorem low_cons (t x : Nat) (l : Bag) :
    low t (x :: l) = low t l + if x < t then 1 else 0 := by
  by_cases h : x < t <;> simp [low, h]

theorem low_perm {l r : Bag} (h : l.Perm r) (t : Nat) : low t l = low t r :=
  (h.filter _).length_eq

theorem low_succ (x : Nat) (l : Bag) : low (x+1) l = low x l + l.count x := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [low_cons, List.count_cons, beq_iff_eq, ih]
    repeat
      first | omega | split

theorem perm_of_low {l r : Bag} (h : ∀ t, low t l = low t r) : l.Perm r := by
  apply List.perm_iff_count.mpr
  intro x
  have := h (x+1)
  rw [low_succ, low_succ, h x] at this
  omega

theorem low_le (t : Nat) (l : Bag) : low t l ≤ l.length :=
  List.length_filter_le _ _

theorem low_zero {t : Nat} {l : Bag} (h : ∀ x ∈ l, t ≤ x) : low t l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.forall_mem_cons] at h
    simp [ih h.2, Nat.not_lt.mpr h.1]

theorem low_take (t k : Nat) {l : Bag} (h : l.Pairwise (· ≤ ·)) :
    low t (l.take k) = min k (low t l) := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp
    | cons x l =>
      rw [List.pairwise_cons] at h
      rw [List.take_succ_cons, low_cons, low_cons, ih h.2]
      split
      · omega
      · have : low t l = 0 := low_zero fun y hy => Nat.le_trans (by omega : t ≤ x) (h.1 y hy)
        omega

structure Contents where
  live : Bag
  deleted : Bag
deriving Repr

def Same (a b : Contents) := a.live.Perm b.live ∧ a.deleted.Perm b.deleted

def cut (l : Bag) (k : Nat) : Contents :=
  let s := l.mergeSort
  ⟨s.drop k, s.take k⟩

theorem low_cut (l : Bag) (k t : Nat) :
    low t (cut l k).live = low t l - k ∧
    low t (cut l k).deleted = min k (low t l) := by
  have h : l.mergeSort.Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by intros; simp_all; omega) (by intros; simp; omega) l).imp
        (by simp)
  have p : low t l.mergeSort = low t l := low_perm (List.mergeSort_perm _ _) _
  have u := low_take t k h
  have v := low_app t (l.mergeSort.take k) (l.mergeSort.drop k)
  rw [List.take_append_drop] at v
  simp only [cut]
  omega

inductive Mod where
  | ins (x : Nat)
  | pop
deriving Repr

def step (s : Contents) : Mod → Contents
  | .ins x => ⟨x :: s.live, s.deleted⟩
  | .pop => ⟨(cut s.live 1).live, (cut s.live 1).deleted ++ s.deleted⟩

def run (q : Bag) (ops : List Mod) : Contents :=
  ops.foldl step ⟨q, []⟩

/-- Track occupancy and successful pops without touching keys. -/
def sizes (s : Nat × Nat) : Mod → Nat × Nat
  | .ins _ => (s.1 + 1, s.2)
  | .pop => (s.1 - 1, s.2 + min 1 s.1)

def delta (n : Nat) (ops : List Mod) := (ops.foldl sizes (n, 0)).2

def counts (s : Contents) := (s.live.length, s.deleted.length)

theorem step_counts (s : Contents) (op : Mod) :
    counts (step s op) = sizes (counts s) op := by
  cases op <;> simp [counts, step, sizes, cut, Nat.add_comm]

theorem run_counts (s : Contents) (ops : List Mod) :
    counts (ops.foldl step s) = ops.foldl sizes (counts s) := by
  induction ops generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, ih, step_counts]

theorem run_delta (q : Bag) (ops : List Mod) :
    (run q ops).deleted.length = delta q.length ops :=
  congrArg Prod.snd (run_counts ⟨q, []⟩ ops)

def pops (ops : List Mod) := (ops.filter fun op => match op with
  | .ins _ => false
  | .pop => true).length

/-- All counts refer to the same threshold. Here a is the run starting
empty and b is the run starting with x cheap items. -/
def Inv (x t : Nat) (a b : Contents) (d : Nat) :=
  low t b.live = (x + low t a.deleted - d) + low t a.live ∧
  low t b.deleted = min d (x + low t a.deleted)

theorem insert_inv {x t d : Nat} {a b : Contents} (h : Inv x t a b d) (y : Nat) :
    Inv x t (step a (.ins y)) (step b (.ins y)) d := by
  simp only [Inv, step, low_cons] at *
  omega

theorem pop_inv {x t d i : Nat} {a b : Contents} (h : Inv x t a b d)
    (hi : i = 1 ∨ (i = 0 ∧ low t b.live = 0)) :
    Inv x t (step a .pop) (step b .pop) (d+i) := by
  simp only [Inv, step, low_app, (low_cut a.live 1 t).1, (low_cut a.live 1 t).2,
    (low_cut b.live 1 t).1, (low_cut b.live 1 t).2] at *
  omega

theorem fold_inv {x t d : Nat} {a b : Contents} (h : Inv x t a b d)
    (ops : List Mod) :
    Inv x t (ops.foldl step a) (ops.foldl step b) (d + pops ops) := by
  induction ops generalizing d a b with
  | nil => exact h
  | cons op ops ih =>
    cases op with
    | ins y => exact ih (insert_inv h y)
    | pop =>
      have e : d + pops (.pop :: ops) = d + 1 + pops ops := by
        simp [pops, Nat.add_assoc, Nat.add_comm]
      rw [e]
      exact ih (pop_inv h (.inl rfl))

theorem effective_inv {x t : Nat} {a b : Contents} (h : Inv x t a b b.deleted.length)
    (ops : List Mod) :
    Inv x t (ops.foldl step a) (ops.foldl step b) (ops.foldl step b).deleted.length := by
  induction ops generalizing a b with
  | nil => exact h
  | cons op ops ih =>
    apply ih
    cases op with
    | ins y => exact insert_inv h y
    | pop =>
      have e : (step b .pop).deleted.length = b.deleted.length + min 1 b.live.length :=
        congrArg Prod.snd (step_counts b .pop)
      rw [e]
      have := low_le t b.live
      exact pop_inv h (by omega)

theorem init_inv (q : Bag) (t : Nat) : Inv (low t q) t ⟨[], []⟩ ⟨q, []⟩ 0 := by
  simp [Inv]

theorem run_low (q : Bag) (ops : List Mod) (t : Nat) :
    low t (run q ops).live =
      low t q + low t (run [] ops).deleted - delta q.length ops + low t (run [] ops).live := by
  rw [← run_delta]
  exact (effective_inv (init_inv q t) ops).1

theorem run_low_all (q : Bag) (ops : List Mod) (t : Nat) :
    low t (run q ops).live =
      low t q + low t (run [] ops).deleted - pops ops + low t (run [] ops).live := by
  simpa only [run, Nat.zero_add] using (fold_inv (init_inv q t) ops).1

def raw (p : Nat → Bool) (s : List (Option Nat)) (q : Nat) :=
  s.foldl (fun n op => match op with
    | some x => n + (if p x then 1 else 0)
    | none => n - 1) q

private theorem min_split (w : Nat → Nat) (x : Nat) (xs : Bag) :
    ∃ y ys, (y :: ys).Perm (x :: xs) ∧ ∀ z ∈ ys, w y ≤ w z := by
  induction xs generalizing x with
  | nil => exact ⟨x, [], .refl _, by simp⟩
  | cons a xs ih =>
    obtain ⟨y, ys, hp, hm⟩ := ih a
    by_cases h : w x ≤ w y
    · refine ⟨x, y :: ys, hp.cons _, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hi
      · exact h
      · exact Nat.le_trans h (hm z hi)
    · refine ⟨y, x :: ys, (List.Perm.swap _ _ _).trans (hp.cons _), ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hi
      · omega
      · exact hm z hi

theorem block (s : List (Option Nat)) (w : Nat → Nat) :
    ∃ D F : List Nat, ∃ k : Nat, (D++F).Perm (s.filterMap id) ∧
      ∀ v : Nat → Nat, (∀ x ∈ s.filterMap id, ∀ y ∈ s.filterMap id,
        w x ≤ w y ↔ v x ≤ v y) → ∀ t q : Nat,
        raw (fun x => decide (v x < t)) s q =
        (q + D.countP (fun x => decide (v x < t)) - k) +
          F.countP (fun x => decide (v x < t)) := by
  rw [← List.reverse_reverse s]
  generalize s.reverse = r
  induction r with
  | nil => exact ⟨[], [], 0, .refl _, by simp [raw]⟩
  | cons op r ih =>
    obtain ⟨D,F,k,hp,hr⟩ := ih
    cases op with
    | some x =>
      simp only [List.reverse_cons, List.filterMap_append]
      change ∃ D F : List Nat, ∃ k : Nat, (D++F).Perm (r.reverse.filterMap id ++ [x]) ∧ _
      refine ⟨D,F++[x],k,by rw [← List.append_assoc]; exact hp.append_right _, ?_⟩
      intro v hv t q
      have h := hr v (fun a ha b hb =>
        hv a (List.mem_append_left _ ha) b (List.mem_append_left _ hb)) t q
      simp only [raw, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.countP_append, List.countP_cons, List.countP_nil] at *
      omega
    | none =>
      simp only [List.reverse_cons, List.filterMap_append,
        show [none].filterMap (id : Option Nat → Option Nat) = [] by rfl, List.append_nil]
      cases F with
      | nil =>
        refine ⟨D,[],k+1,hp,?_⟩
        intro v hv t q
        have h := hr v hv t q
        simp only [raw, List.foldl_append, List.foldl_cons, List.foldl_nil, List.countP_nil] at *
        omega
      | cons x xs =>
        obtain ⟨y,ys,hy,hm⟩ := min_split w x xs
        have hp' := (hy.append_left D).trans hp
        refine ⟨y::D,ys,k+1,List.perm_middle.symm.trans hp',?_⟩
        intro v hv t q
        have h := hr v hv t q
        rw [← hy.countP_eq, List.countP_cons] at h
        simp only [raw, List.foldl_append, List.foldl_cons, List.foldl_nil, List.countP_cons,
          decide_eq_true_eq] at h ⊢
        by_cases ht : v y < t
        · rw [ite_eq_left ht] at h ⊢
          omega
        · have he : ys.countP (fun z => decide (v z < t)) = 0 := by
            apply List.countP_eq_zero.mpr
            intro z hz
            have la := (hv y (hp'.subset (by simp)) z
              (hp'.subset (by simp [hz]))).mp (hm z hz)
            simp only [decide_eq_true_eq]
            omega
          rw [ite_eq_right ht, he] at h ⊢
          omega
end LinearMatroid.Sync

namespace LinearMatroid.Sync

/-- Replace each label with its priority rank. -/
def asOps (w : Nat → Nat) (xs : List (Option Nat)) : List Mod :=
  xs.map fun op => match op with
    | some x => .ins (w x)
    | none => .pop

theorem raw_fold (w : Nat → Nat) (t : Nat) (xs : List (Option Nat)) (a : Contents) :
    low t ((asOps w xs).foldl step a).live =
      raw (fun x => decide (w x < t)) xs (low t a.live) := by
  induction xs generalizing a with
  | nil => rfl
  | cons op xs ih =>
    cases op with
    | some x =>
      change low t ((asOps w xs).foldl step (step a (.ins (w x)))).live =
        raw (fun x => decide (w x < t)) xs (low t a.live + if decide (w x < t) then 1 else 0)
      simp only [ih, step, low_cons, decide_eq_true_eq]
    | none =>
      change low t ((asOps w xs).foldl step (step a .pop)).live =
        raw (fun x => decide (w x < t)) xs (low t a.live - 1)
      simp only [ih, step, (low_cut a.live 1 t).1]

theorem raw_run (w : Nat → Nat) (t : Nat) (xs : List (Option Nat)) (q : Bag) :
    low t (run q (asOps w xs)).live =
      raw (fun x => decide (w x < t)) xs (low t q) :=
  raw_fold w t xs ⟨q, []⟩

theorem run_deleted (q : Bag) (ops : List Mod) (t : Nat) :
    low t (run q ops).deleted =
      min (delta q.length ops) (low t q + low t (run [] ops).deleted) := by
  rw [← run_delta]
  exact (effective_inv (init_inv q t) ops).2

/-- The three steps of synchronisation, with arbitrary offline and batch
solvers. The old state is q. The result contains this block's deletions. -/
def synchronise (offline : List Mod → Contents) (batch : Bag → Nat → Contents)
    (q : Bag) (ops : List Mod) : Contents :=
  let a := offline ops
  let b := batch (q ++ a.deleted) (delta q.length ops)
  ⟨b.live ++ a.live, b.deleted⟩

theorem paired_sizes (q : Nat) (ops : List Mod) (s r : Nat × Nat)
    (larger : r.1 ≤ s.1) (mass : s.1+s.2 ≤ q+r.1+r.2) :
    (ops.foldl sizes s).2 ≤ q + (ops.foldl sizes r).2 := by
  induction ops generalizing s r with
  | nil => simp only [List.foldl_nil]; omega
  | cons op ops ih =>
    simp only [List.foldl_cons]
    apply ih <;> cases op <;> simp only [sizes] <;> omega

/-- Even when some pops from the empty start fail, the real number
of successful deletions is a valid batch size. -/
theorem delta_valid (q : Bag) (ops : List Mod) :
    delta q.length ops ≤ q.length + (run [] ops).deleted.length := by
  rw [run_delta]
  exact paired_sizes _ _ _ _ (by simp) (by simp)

theorem sync_correct {offline : List Mod → Contents} {batch : Bag → Nat → Contents}
    (off : ∀ ops, Same (offline ops) (run [] ops))
    (sel : ∀ (l : Bag) k, k ≤ l.length → Same (batch l k) (cut l k))
    (q : Bag) (ops : List Mod) :
    Same (synchronise offline batch q ops) (run q ops) := by
  let b := q ++ (offline ops).deleted
  let k := delta q.length ops
  obtain ⟨f, d⟩ := off ops
  have h := sel b k (by
    simp only [b, List.length_append, d.length_eq]
    exact delta_valid q ops)
  constructor
  · apply perm_of_low
    intro t
    change low t ((batch b k).live ++ (offline ops).live) = _
    rw [low_app, low_perm h.1, (low_cut b k t).1, low_perm f, run_low q ops t]
    simp only [b, k, low_app, low_perm d]
  · apply perm_of_low
    intro t
    change low t (batch b k).deleted = _
    rw [low_perm h.2, (low_cut b k t).2, run_deleted]
    simp only [b, k, low_app, low_perm d]

theorem same_refl (a : Contents) : Same a a := ⟨.refl _, .refl _⟩

theorem sync_exact (q : Bag) (ops : List Mod) :
    Same (synchronise (run []) cut q ops) (run q ops) :=
  sync_correct (fun _ => same_refl _) (fun _ _ _ => same_refl _) _ _

end LinearMatroid.Sync

namespace LinearMatroid.Sync

/-- An observer sees either a singleton minimum (or empty if none)
or all pops since the last reveal, in arbitrary order. -/
inductive Query where
  | findMin
  | reveal

abbrev Epoch := List Mod × Query

def observe (eval : Bag → List Mod → Contents) (s : Contents)
    (epoch : Epoch) : Bag × Contents :=
  let r := eval s.live epoch.1
  let pending := r.deleted ++ s.deleted
  match epoch.2 with
  | .reveal => (pending, ⟨r.live, []⟩)
  | .findMin => ((cut r.live 1).deleted, ⟨r.live, pending⟩)

def report (eval : Bag → List Mod → Contents) (s : Contents) :
    List Epoch → List Bag × Contents
  | [] => ([], s)
  | e :: es =>
    let first := observe eval s e
    let rest := report eval first.2 es
    (first.1 :: rest.1, rest.2)

theorem run_perm {q q' : Bag} (h : q.Perm q') (ops : List Mod) :
    Same (run q ops) (run q' ops) := by
  constructor <;> apply perm_of_low <;> intro t
  · rw [run_low q ops, run_low q' ops, low_perm h, h.length_eq]
  · rw [run_deleted q ops, run_deleted q' ops, low_perm h, h.length_eq]

theorem observe_correct {eval : Bag → List Mod → Contents}
    (correct : ∀ q ops, Same (eval q ops) (run q ops))
    {s u : Contents} (h : Same s u) (e : Epoch) :
    (observe eval s e).1.Perm (observe run u e).1 ∧
      Same (observe eval s e).2 (observe run u e).2 := by
  rcases e with ⟨ops, query⟩
  have h₁ := correct s.live ops
  have h₂ := run_perm h.1 ops
  have l := h₁.1.trans h₂.1
  have d := (h₁.2.trans h₂.2).append h.2
  cases query with
  | reveal => exact ⟨d, l, .refl _⟩
  | findMin =>
    refine ⟨?_, l, d⟩
    apply perm_of_low
    intro t
    change low t (cut (eval s.live ops).live 1).deleted =
      low t (cut (run u.live ops).live 1).deleted
    rw [(low_cut _ _ _).2, (low_cut (run u.live ops).live 1 t).2, low_perm l]

inductive SameReports : List Bag → List Bag → Prop where
  | nil : SameReports [] []
  | cons {a b as bs} : List.Perm a b → SameReports as bs → SameReports (a::as) (b::bs)

/-- Correctness for any sequence of query epochs. Prefixes ending in
unobserved modifications need not be evaluated until the next query. -/
theorem sync_trace {offline : List Mod → Contents} {batch : Bag → Nat → Contents}
    (off : ∀ ops, Same (offline ops) (run [] ops))
    (sel : ∀ (l : Bag) k, k ≤ l.length → Same (batch l k) (cut l k))
    {s u : Contents} (h : Same s u) (es : List Epoch) :
    SameReports (report (synchronise offline batch) s es).1 (report run u es).1 ∧
    Same (report (synchronise offline batch) s es).2 (report run u es).2 := by
  induction es generalizing s u with
  | nil => exact ⟨.nil, h⟩
  | cons e es ih =>
    obtain ⟨heads, next⟩ := observe_correct (sync_correct off sel) h e
    obtain ⟨tails, final⟩ := ih next
    exact ⟨.cons heads tails, final⟩

end LinearMatroid.Sync

namespace LinearMatroid.Sync

/-- Standard batched selection charge in an epoch. The +1 pays for
output even when the entire heap is taken. n is a bound on the size
of the heap at any selection. Division and logarithm are floored. -/
def charge (n d : Nat) := d * (1 + (n/d).log2)

private theorem log_allowance (r k : Nat) (hk : 0 < k) :
    (r.log2 - (k.log2+1))*k ≤ r := by
  by_cases h : r.log2 ≤ k.log2+1
  · simp [Nat.sub_eq_zero_of_le h]
  have hr : r ≠ 0 := by have := Nat.log2_le_self r; omega
  have bound : k < 2^(k.log2+1) :=
    (Nat.log2_lt (by omega : k ≠ 0)).mp (by omega)
  calc
    _ ≤ 2^(r.log2-(k.log2+1)) * 2^(k.log2+1) :=
      Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_of_lt bound)
    _ = 2^r.log2 := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    _ ≤ r := Nat.log2_self_le hr

theorem charge_one (n d k : Nat) (hk : 0 < k) :
    charge n d ≤ d*(2+k.log2) + n/k := by
  let j := (n/d).log2 - (k.log2+1)
  have hj : d*j ≤ n/k := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left d (log_allowance (n/d) k hk))
      (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self n d)
  have ha : 1 + (n/d).log2 ≤ 2+k.log2+j := by unfold j; omega
  exact Nat.le_trans (Nat.mul_le_mul_left d ha) (by rw [Nat.mul_add d (2+k.log2)]; omega)

theorem charge_sum (n k : Nat) (hk : 0 < k) (ds : List Nat) :
    (ds.map (charge n)).sum ≤ ds.sum*(2+k.log2) + ds.length*(n/k) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have := charge_one n d k hk
    omega

/-- One term per observation, including observations with no successful
pops. This accounts for the selector charges only, with no restriction
on how the block lengths or deletion counts vary. -/
theorem batch_total (n : Nat) (ds : List Nat) :
    (ds.map (charge n)).sum ≤ ds.sum*(2+ds.length.log2) + n := by
  cases ds with
  | nil => simp
  | cons d ds =>
    apply Nat.le_trans (charge_sum n (d::ds).length (by simp) (d::ds))
    have h := Nat.div_mul_le_self n (d::ds).length
    rw [Nat.mul_comm] at h
    exact Nat.add_le_add_left h _

end LinearMatroid.Sync

namespace LinearMatroid.Sync

/-- Pay for deletions observed at epoch i using the epoch number available
at that time. This does not use the eventual number of observations. -/
def onlineCharge (i : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d*(3+2*i.log2) + onlineCharge (i+1) ds

private theorem telescope (n i : Nat) (hi : 0 < i) :
    n/((i+1)*(i+1)) + n/(i+1) ≤ n/i := by
  rw [← Nat.div_div_eq_div_mul, Nat.le_div_iff_mul_le hi, Nat.add_mul]
  have a := Nat.div_mul_le_self (n/(i+1)) (i+1)
  have b := Nat.div_mul_le_self n (i+1)
  rw [Nat.mul_succ] at a b
  rw [Nat.add_comm]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) a) _) b

theorem online_one (n d i : Nat) (hi : 0 < i) :
    charge n d ≤ d*(3+2*i.log2) + n/(i*i) := by
  have p := Nat.mul_pos hi hi
  have ht : i < 2^(i.log2+1) := (Nat.log2_lt (by omega : i ≠ 0)).mp (by omega)
  have hl : (i*i).log2 < i.log2+1+(i.log2+1) := by
    apply (Nat.log2_lt (by omega : i*i ≠ 0)).mpr
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt ht ht
  apply Nat.le_trans (charge_one n d (i*i) p)
  have := Nat.mul_le_mul_left d (by omega : 2+(i*i).log2 ≤ 3+2*i.log2)
  omega

private theorem online_tail (n i : Nat) (hi : 0 < i) (ds : List Nat) :
    (ds.map (charge n)).sum ≤ onlineCharge (i+1) ds + n/i := by
  induction ds generalizing i with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, onlineCharge]
    have := ih (i+1) (by omega)
    have := online_one n d (i+1) (by omega)
    have := telescope n i hi
    omega

/-- Stronger version with a local O(1 + log i) charge per successful
deletion at observation i. The extra linear allowance is independent
of the eventual number of observations. -/
theorem online_total (n : Nat) (ds : List Nat) :
    (ds.map (charge n)).sum ≤ onlineCharge 1 ds + 2*n := by
  cases ds with
  | nil => simp
  | cons d ds =>
    simp only [List.map_cons, List.sum_cons, onlineCharge]
    have a := online_tail n 1 (by decide) ds
    have b := online_one n d 1 (by decide)
    simp only [Nat.one_mul, Nat.div_one] at a b
    omega

end LinearMatroid.Sync

namespace LinearMatroid.Sync

/-- An upper envelope for aggregate candidates in the descending
binomial rank sweep, summed from low to high rank. The fuel is the
number of ranks considered, and may exceed the height. -/
def sweepCost (b m : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => min (2*b+1) m + sweepCost b (m/2) n

theorem sweep_linear (b m n : Nat) : sweepCost b m n ≤ 2*m := by
  induction n generalizing m with
  | zero => simp [sweepCost]
  | succ n ih =>
    rw [sweepCost]
    have := ih (m/2)
    omega

theorem sweep_charge (b m n : Nat) (hb : 0 < b) :
    sweepCost b m n ≤ 4 * charge m b := by
  induction n generalizing m with
  | zero => simp [sweepCost]
  | succ n ih =>
    by_cases small : m < 2*b
    · have := sweep_linear b m (n+1)
      have aux := Nat.mul_le_mul_left b (by omega : 1 ≤ 1 + (m/b).log2)
      rw [Nat.mul_one] at aux
      unfold charge
      omega
    have half : 0 < m/2/b := Nat.div_pos (by omega) hb
    have he : m/2/b = m/b/2 := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    have hs := Nat.log2_self_le (by omega : m/2/b ≠ 0)
    have hl : (m/2/b).log2 + 1 ≤ (m/b).log2 := by
      apply (Nat.le_log2 (by omega : m/b ≠ 0)).mpr
      rw [Nat.pow_succ]
      omega
    have ha := Nat.mul_le_mul_left b (Nat.add_le_add_left hl 1)
    rw [← Nat.add_assoc, Nat.mul_add b (1+(m/2/b).log2), Nat.mul_one] at ha
    rw [sweepCost]
    specialize ih (m/2)
    unfold charge at *
    omega

end LinearMatroid.Sync

namespace LinearMatroid.Sync

theorem charge_mono {m n : Nat} (h : m ≤ n) (b : Nat) : charge m b ≤ charge n b := by
  have hd : m/b ≤ n/b := Nat.div_le_div_right h
  have hlog : (m/b).log2 ≤ (n/b).log2 := by
    by_cases hz : m/b = 0
    · have := Nat.log2_le_self (m/b)
      omega
    apply (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hz) hd))).mpr
    exact Nat.le_trans (Nat.log2_self_le hz) hd
  exact Nat.mul_le_mul_left b (Nat.add_le_add_left hlog 1)

/-- Zero-size deletions bypass the rank sweep entirely. -/
def swept (m b ranks : Nat) := if b = 0 then 0 else sweepCost b m ranks

theorem all_sweeps (n : Nat) (ds : List Nat) (ms heights : Nat → Nat)
    (hm : ∀ i, ms i ≤ n) :
    (ds.zipIdx.map (fun p => swept (ms p.2) p.1 (heights p.2))).sum ≤
      4 * (onlineCharge 1 ds + 2*n) := by
  have aux (k : Nat) : ((ds.zipIdx k).map (fun p => swept (ms p.2) p.1 (heights p.2))).sum ≤
      4 * (ds.map (charge n)).sum := by
    induction ds generalizing k with
    | nil => simp
    | cons d ds ih =>
      have hd : swept (ms k) d (heights k) ≤ 4 * charge n d := by
        unfold swept
        split
        · omega
        · exact Nat.le_trans (sweep_charge _ _ _ (by omega))
            (Nat.mul_le_mul_left 4 (charge_mono (hm k) d))
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, Nat.mul_add]
      exact Nat.add_le_add hd (ih (k+1))
  exact Nat.le_trans (aux 0) (Nat.mul_le_mul_left 4 (online_total n ds))

end LinearMatroid.Sync
