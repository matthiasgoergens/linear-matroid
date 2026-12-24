import LinearMatroid.OddPerm

/-! Block reports on a single queue. Label (j,x) is the x-th item of
row j. Insert all b*k labels in a fixed order. In each of k rounds
delete b minima and disclose the unordered bag. In the hard family
each row is an independent permutation of 0,...,k-1. Give its i-th
entry priority (i,j) in lexicographic order. The report of round i
therefore contains exactly one label from each row. We reason directly
about these report memberships, with arbitrary Boolean queries. -/

namespace LinearMatroid.MeldLower
open OddRank

abbrev Rows := List (List Nat)
abbrev Report := Nat → List (Nat × Nat)

def Valid (k b : Nat) (xs : Rows) :=
  xs.length = b ∧ ∀ row ∈ xs, row.Perm (List.range k)

def Emits (k : Nat) (xs : Rows) (out : Report) :=
  ∀ i < k, ∀ j row, xs[j]? = some row → ∀ x,
    (j,x) ∈ out i ↔ row[i]? = some x

theorem distinguish {k b : Nat} {xs ys : Rows} {out : Report}
    (vx : Valid k b xs) (vy : Valid k b ys)
    (hx : Emits k xs out) (hy : Emits k ys out) : xs = ys := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < b
  · have jx : j < xs.length := by rw [vx.1]; exact hj
    have jy : j < ys.length := by rw [vy.1]; exact hj
    have lx := (vx.2 xs[j] (List.getElem_mem jx)).length_eq
    have ly := (vy.2 ys[j] (List.getElem_mem jy)).length_eq
    simp only [List.length_range] at lx ly
    rw [List.getElem?_eq_getElem jx,List.getElem?_eq_getElem jy]
    congr 1
    apply List.ext_getElem?
    intro i
    by_cases hi : i < k
    · have ix : i < xs[j].length := by omega
      have h := (hx i hi j xs[j] (List.getElem?_eq_getElem jx) xs[j][i]).mpr
        (List.getElem?_eq_getElem ix)
      exact (List.getElem?_eq_getElem ix).trans
        ((hy i hi j ys[j] (List.getElem?_eq_getElem jy) xs[j][i]).mp h).symm
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  · rw [List.getElem?_eq_none (by rw [vx.1]; omega),
        List.getElem?_eq_none (by rw [vy.1]; omega)]

private theorem inputs (k b : Nat) :
    ∃ ts : List Rows, ts.Nodup ∧ ts.length = (fact k)^b ∧ ∀ t ∈ ts, Valid k b t := by
  induction b with
  | zero => exact ⟨[[]],by simp,by simp,by simp [Valid]⟩
  | succ b ih =>
    obtain ⟨ts,nd,len,ok⟩ := ih
    obtain ⟨ps,dp,lp,hp⟩ := orders (List.range k) List.nodup_range
    refine ⟨ps.flatMap (fun p => ts.map (p :: ·)),?_,?_,?_⟩
    · apply List.pairwise_flatMap.mpr
      refine ⟨fun _ _ => List.Pairwise.map _ (fun _ _ ne e => ne (List.cons.inj e).2) nd,?_⟩
      apply List.Pairwise.imp _ dp
      intro a c ne x hx y hy eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact ne (List.cons.inj eq).1
    · have constant (xs : List (List Nat)) (v : Nat) :
          (xs.map (fun _ => v)).sum = xs.length * v := by
        induction xs <;> simp [*,Nat.succ_mul,Nat.add_comm]
      simp [List.length_flatMap,len,constant,lp,Nat.pow_succ,Nat.mul_comm]
    · intro t ht
      obtain ⟨p,hp',w⟩ := List.mem_flatMap.mp ht
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp w
      exact ⟨by simp [(ok l hl).1],List.forall_mem_cons.mpr ⟨hp _ hp',(ok l hl).2⟩⟩

/-- Even an arbitrary binary question about the input is allowed. -/
inductive Tree where
  | answer (out : Report)
  | ask (test : Rows → Bool) (yes no : Tree)

def depth : Tree → Nat
  | .answer _ => 0
  | .ask _ a b => max (depth a) (depth b) + 1

def run (xs : Rows) : Tree → Report
  | .answer out => out
  | .ask t a b => if t xs then run xs a else run xs b

private def leaves : Tree → List Report
  | .answer out => [out]
  | .ask _ a b => leaves a ++ leaves b

private theorem reached (xs : Rows) (t : Tree) : run xs t ∈ leaves t := by
  induction t with
  | answer => simp [run,leaves]
  | ask p a b l r => cases h : p xs <;> simp [run,leaves,h,l,r]

private theorem capacity (t : Tree) : (leaves t).length ≤ 2 ^ depth t := by
  induction t with
  | answer => exact Nat.le_refl _
  | ask p a b l r =>
    have := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_max_left (depth a) (depth b))
    have := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_max_right (depth a) (depth b))
    simp only [leaves,List.length_append,depth,Nat.pow_succ]
    omega

def Correct (k b : Nat) (t : Tree) :=
  ∀ xs, Valid k b xs → Emits k xs (run xs t)

theorem lower {k b : Nat} {t : Tree} (ok : Correct k b t) :
    (fact k)^b ≤ 2 ^ depth t := by
  obtain ⟨ts,nd,len,h⟩ := inputs k b
  have dis : (ts.map (fun x => run x t)).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp_of_mem
      (fun ha hb ne e => ne (distinguish (h _ ha) (h _ hb)
        (ok _ (h _ ha)) (by rw [e]; exact ok _ (h _ hb)))) nd)
  have sub : ts.map (fun x => run x t) ⊆ leaves t := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    exact reached x t
  simpa [len] using Nat.le_trans (dis.length_le_of_subset sub) (capacity t)

theorem logarithmic {m b l : Nat} {t : Tree} (large : 2^l ≤ m)
    (ok : Correct (2*m) b t) : l*m*b ≤ depth t := by
  have h := Nat.le_trans (Nat.pow_le_pow_left (Nat.le_trans (Nat.pow_le_pow_left large m) (growth m)) b)
    (lower ok)
  rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.mul_assoc] at h
  exact Nat.le_of_not_gt fun bad => Nat.not_lt_of_ge h (Nat.pow_lt_pow_right (by decide) bad)

/-- For k = 2^(l+1) reports this gives twice the depth at least b*k*l. -/
theorem power_two {l b : Nat} {t : Tree} (ok : Correct (2^(l+1)) b t) :
    b * 2^(l+1) * l ≤ 2 * depth t := by
  rw [Nat.pow_succ, Nat.mul_comm (2^l) 2] at ok ⊢
  have bound := Nat.mul_le_mul_left 2 (logarithmic (l:=l) (Nat.le_refl _) ok)
  simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using bound

end LinearMatroid.MeldLower
