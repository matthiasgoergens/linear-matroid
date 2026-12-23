import LinearMatroid.Sync

/-! A batch rejects its K minima, keeps N middle elements live and
accepts the remaining maxima. Scale thresholds by a positive factor a.
Distinct keys here denote occurrences after deterministic tie breaking. -/
namespace LinearMatroid.TwoScale
open Sync

def ceil (N a : Nat) := (N+a-1)/a

theorem ceil_le {a : Nat} (pos : 0 < a) (N m : Nat) :
    ceil N a ≤ m ↔ N ≤ a*m := by
  rw [ceil,Nat.div_le_iff_le_mul pos,Nat.mul_comm m a]
  omega

theorem ceil_cover {a : Nat} (pos : 0 < a) (N : Nat) : N ≤ a*ceil N a :=
  (ceil_le pos N _).mp (Nat.le_refl _)

theorem ceil_strict {a : Nat} (pos : 0 < a) {N p : Nat} (h : p < ceil N a) : a*p < N :=
  Nat.lt_of_not_ge fun e => Nat.not_le_of_gt h ((ceil_le pos N p).mpr e)

theorem after_min {a q p : Nat} (K : Nat) (h : q ≤ a*p) :
    q-K ≤ a*(p-K/a) := by
  have d := Nat.div_mul_le_self K a
  rw [Nat.mul_comm] at d
  rw [Nat.mul_sub]
  omega

/-- The total size invariant pays for *both* the rounded minimum pops
and the rounded live quota. -/
theorem feasible {a q p K N : Nat} (pos : 0 < a) (h : q ≤ a*p) (ok : K+N ≤ q) :
    K/a + ceil N a ≤ p := by
  have k : K/a ≤ p := (Nat.div_le_iff_le_mul pos).mpr (by rw [Nat.mul_comm p]; omega)
  have g := (ceil_le pos N (p-K/a)).mpr (Nat.le_trans (by omega) (after_min K h))
  omega

theorem preserve {a q p : Nat} (pos : 0 < a) (K N : Nat) (h : q ≤ a*p) :
    min N (q-K) ≤ a * min (ceil N a) (p-K/a) := by
  have h₁ := after_min K h
  have h₂ := ceil_cover pos N
  cases Nat.le_total (ceil N a) (p-K/a) with
  | inl e => rw [Nat.min_eq_left e]; omega
  | inr e => rw [Nat.min_eq_right e]; omega

theorem reject_guard {a q p K : Nat} (h : q ≤ a*p) (r : p ≤ K/a) :
    q ≤ K := by
  have := after_min K h
  rw [Nat.sub_eq_zero_of_le r,Nat.mul_zero] at this
  omega

theorem live_guard {a q p K N : Nat} (pos : 0 < a) (h : q ≤ a*p)
    (r : p-K/a < ceil N a) : q-K < N :=
  Nat.lt_of_le_of_lt (after_min K h) (ceil_strict pos r)

def rest (l : Bag) (K : Nat) := (cut l K).live
def live (l : Bag) (K N : Nat) := (rest l K).take N
def accepted (l : Bag) (K N : Nat) := (rest l K).drop N
def rejected (l : Bag) (K : Nat) := (cut l K).deleted

def Scale (a : Nat) (q p : Bag) := ∀ t, low t q ≤ a * low t p

theorem scale_size {a : Nat} {q p : Bag} (h : Scale a q p) : q.length ≤ a*p.length := by
  have bound (l : Bag) (x : Nat) (hx : x ∈ l) : x ≤ l.sum := by
    induction l with
    | nil => contradiction
    | cons y l ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp hx with rfl|hx
      · omega
      · have := ih hx; omega
  have full : low (q.sum+1) q = q.length := by
    unfold low
    rw [List.filter_eq_self.mpr (by
      intro x hx
      exact decide_eq_true (Nat.lt_succ_of_le (bound q x hx)))]
  rw [←full]
  exact Nat.le_trans (h _) (Nat.mul_le_mul_left _ (low_le _ _))

/-- The sample can schedule the specified minimum pops followed by
exactly the excess maximum pops, leaving the prescribed live count. -/
theorem schedule {a K N : Nat} {q p : Bag} (pos : 0 < a) (h : Scale a q p)
    (ok : K+N ≤ q.length) :
    K/a + ceil N a ≤ p.length ∧
    (rejected p (K/a)).length = K/a ∧
    (live p (K/a) (ceil N a)).length = ceil N a ∧
    (accepted p (K/a) (ceil N a)).length = p.length - (K/a + ceil N a) := by
  have := feasible pos (scale_size h) ok
  simp only [rejected,live,accepted,rest,cut,List.length_take,List.length_drop,
    List.length_mergeSort]
  omega

private theorem sorted (l : Bag) : l.mergeSort.Pairwise (· ≤ ·) :=
  (List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (by intros; simp_all; omega) (by intros; simp; omega) l).imp (by simp)

private theorem ordered (l : Bag) (K : Nat) : (rest l K).Pairwise (· ≤ ·) :=
  (sorted l).drop

private theorem distinct {l : Bag} (nd : l.Nodup) (K : Nat) : (rest l K).Nodup :=
  (List.drop_sublist K _).nodup ((List.mergeSort_perm l _).nodup_iff.mpr nd)

theorem live_low (l : Bag) (K N t : Nat) : low t (live l K N) = min N (low t l-K) := by
  rw [live,low_take t N (ordered l K),rest,(low_cut ..).1]

theorem scale {a : Nat} {q p : Bag} (pos : 0 < a) (K N : Nat) (h : Scale a q p) :
    Scale a (live q K N) (live p (K/a) (ceil N a)) := by
  intro t
  rw [live_low,live_low]
  exact preserve pos K N (h t)

private theorem left {l : Bag} {x k : Nat} (s : l.Pairwise (· ≤ ·)) (hx : x ∈ l.take k) :
    low x l < k := by
  have le : low x (l.take k) < (l.take k).length := by
    have alt := List.filter_append_perm (fun y => decide (y < x)) (l.take k)
    have mem : x ∈ (l.take k).filter (fun y => !decide (y < x)) := by simp [hx]
    have := List.length_pos_of_mem mem
    have eq := alt.length_eq
    rw [List.length_append] at eq
    unfold low
    omega
  rw [List.length_take,low_take _ _ s] at le
  omega

private theorem right {l : Bag} {x k : Nat} (s : l.Pairwise (· ≤ ·)) (nd : l.Nodup)
    (hx : x ∈ l.drop k) : k ≤ low x l := by
  have p := List.take_append_drop k l
  have sep := (List.pairwise_append.mp (p.symm ▸ s : (l.take k ++ l.drop k).Pairwise (· ≤ ·))).2.2
  have ne := (List.nodup_append.mp (p.symm ▸ nd : (l.take k ++ l.drop k).Nodup)).2.2
  have all : low x (l.take k) = (l.take k).length := by
    unfold low
    rw [List.filter_eq_self.mpr (by
      intro y hy
      exact decide_eq_true (Nat.lt_of_le_of_ne (sep y hy x hx) (ne y hy x hx)))]
  have h := List.length_pos_of_mem hx
  rw [List.length_drop] at h
  rw [low_take _ _ s,List.length_take] at all
  omega

/-- If the sample rejects y, all full keys at most y have been rejected
before any maximum is removed. -/
theorem reject {a K y : Nat} {q p : Bag} (h : Scale a q p) (nd : p.Nodup)
    (hy : y ∈ rejected p (K/a)) : ∀ x ∈ q, x ≤ y → x ∈ rejected q K := by
  have nd' := (List.mergeSort_perm p (fun a b => decide (a ≤ b))).nodup_iff.mpr nd
  have sep (z : Nat) (hz : z ∈ rest p (K/a)) : y+1 ≤ z := by
    let ps : Bag := p.mergeSort
    have e := List.take_append_drop (K/a) ps
    have s := sorted p
    have le := (List.pairwise_append.mp
      (show (ps.take (K/a) ++ ps.drop (K/a)).Pairwise (· ≤ ·) by rw [e]; exact s)).2.2 y hy z hz
    have ne := (List.nodup_append.mp
      (show (ps.take (K/a) ++ ps.drop (K/a)).Nodup by rw [e]; exact nd')).2.2 y hy z hz
    omega
  have no := low_zero (t:=y+1) (l:=rest p (K/a)) sep
  rw [rest,(low_cut ..).1] at no
  have bound := reject_guard (K:=K) (h (y+1)) (by omega)
  intro x hx le
  have mem := (List.mergeSort_perm q (fun a b => decide (a ≤ b))).symm.subset hx
  have e := List.take_append_drop K q.mergeSort
  rw [← e,List.mem_append] at mem
  rcases mem with m|m
  · exact m
  · have u : x ∈ (rest q K).filter (fun z => decide (z < y+1)) :=
      List.mem_filter.mpr ⟨m,decide_eq_true (by omega)⟩
    have z : 0 < low (y+1) (rest q K) := List.length_pos_of_mem u
    rw [rest,(low_cut ..).1] at z
    omega

/-- A surviving sample representative y protects all full keys at most y
against this batch's maximum pops. They may still have been rejected. -/
theorem protect {a K N y : Nat} {q p : Bag} (pos : 0 < a) (h : Scale a q p)
    (nd : q.Nodup) (hy : y ∈ live p (K/a) (ceil N a)) :
    ∀ x ∈ accepted q K N, y < x := by
  have u := left (k:=ceil N a) (ordered p (K/a)) hy
  rw [rest,(low_cut ..).1] at u
  have z := live_guard pos (h y) u
  intro x hx
  have m := right (k:=N) (ordered q K) (distinct nd K) hx
  rw [rest,(low_cut ..).1] at m
  apply Nat.lt_of_not_ge
  intro le
  have lowle : low x q ≤ low y q := by
    clear h nd z m hx
    induction q with
    | nil => exact Nat.le_refl _
    | cons w q ih =>
      rw [low_cons,low_cons]
      split <;> split <;> omega
  omega

theorem sorted_shrink {n d h s r z t : Nat}
    (majority : n ≤ 2*d) (few : 54*h ≤ n) (sample : 4*s ≤ n+3*h)
    (pops : d ≤ 4*r + 3*h) (marks : 4*r ≤ z+3*h) (residual : z+t ≤ n) :
    8*(s+t) ≤ 7*n := by omega

end LinearMatroid.TwoScale
