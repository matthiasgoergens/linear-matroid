import LinearMatroid.PrefixRows

/-! Disjoint short explanations for winners invisible in small releases. -/
namespace LinearMatroid.ReleaseWitness
open Freeze HiddenFrame LocalOrder PrefixRows Classical
variable {α : Type} (M : Rank α) (P B : Mask α) (x : α)

def witness (l : List α) :=
  Sub (rows l) B ∧ Sp M (join P (rows l)) x

/-- Every deletion of at most t rows still leaves a short explanation.
The output concatenation has no repetitions even between explanations. -/
theorem pack (t d : Nat)
    (miss : ∀ z : List α, z.length ≤ t →
      ∃ l : List α, l.Nodup ∧ l.length ≤ d ∧ witness M P B x l ∧
        ∀ a ∈ l, a ∉ z)
    (k : Nat) (h : (k-1)*d ≤ t) :
    ∃ L : List (List α), L.length = k ∧ L.flatten.Nodup ∧
      L.flatten.length ≤ k*d ∧ ∀ l ∈ L, l.length ≤ d ∧ witness M P B x l := by
  induction k with
  | zero => exact ⟨[],by simp⟩
  | succ k ih =>
    simp only [Nat.succ_sub_one] at h
    obtain ⟨L,e,n,b,u⟩ := ih (Nat.le_trans (Nat.mul_le_mul_right d (Nat.sub_le k 1)) h)
    obtain ⟨l,a,c,w,v⟩ := miss L.flatten (Nat.le_trans b h)
    refine ⟨l::L,by simp [e],?_,?_,?_⟩
    · rw [List.flatten_cons,List.nodup_append]
      exact ⟨a,n,fun y m z j eq => v y m (eq ▸ j)⟩
    · rw [List.flatten_cons,List.length_append,Nat.succ_mul]
      omega
    · simp [c,w]; exact u

/-- An arbitrary row mask pays for all winners it kills simultaneously.
The equality holds even if the contracted mask is dependent. -/
theorem budget (S : Mask α) (xs : List α) (full : ∀ y, y ∈ xs) :
    tally (fun y t => takeItem M allItems y t ∧
      Sp M (pool S allItems t) y) xs = M.r S := by
  have aux (l : List α) :
      tally (fun y t => takeItem M allItems y t ∧ Sp M (pool S allItems t) y) l +
      tally (pick M S allItems) l = tally (takeItem M allItems) l := by
    induction l with
    | nil => rfl
    | cons y t ih =>
      have imp : pick M S allItems y t → takeItem M allItems y t :=
        fun u => ⟨trivial, Rank.smaller (fun _ w => Or.inr w) u.2⟩
      have iff : Sp M (pool S allItems t) y ↔ ¬pick M S allItems y t := by
        simp [Sp,pick,allItems]
      simp only [tally,iff]
      grind
  have a := aux xs
  have b := total M S allItems xs
  rw [greedy_rank,show seen allItems xs = allItems by funext y; simp [seen,full]] at a
  rw [show pool S allItems xs = allItems by funext y; simp [pool,seen,full,allItems]] at b
  omega

/-- Clearing denominators, k trials each of success probability at least
1/k miss with probability at most half. -/
theorem half (k : Nat) (pos : 0 < k) : 2*(k-1)^k ≤ k^k := by
  cases k with
  | zero => omega
  | succ a =>
    have bern (j : Nat) : (a+j)*a^j ≤ a*(a+1)^j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.pow_succ,Nat.pow_succ,Nat.add_succ,← Nat.mul_assoc,
          Nat.mul_right_comm _ _ a,← Nat.mul_assoc a ((a+1)^j)]
        have e : (a+j+1)*a ≤ (a+j)*(a+1) := by
          rw [Nat.add_mul,Nat.mul_add (a+j) a 1]; omega
        exact Nat.le_trans (Nat.mul_le_mul_right _ e)
          (by rw [Nat.mul_right_comm (a+j)]; exact Nat.mul_le_mul_right _ ih)
    rw [Nat.succ_sub_one,Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc,
      Nat.mul_right_comm 2]
    have t := bern a
    rw [← Nat.two_mul] at t
    exact Nat.le_trans t (by rw [Nat.mul_comm a]; exact Nat.mul_le_mul_left _ (by omega))
end LinearMatroid.ReleaseWitness

namespace LinearMatroid.ReleaseWitness
/-- One adaptive trial, scaled to integer masses. At least A/B of the
mass stops, and each continuing branch has the inductive bound. -/
theorem adaptive (A B j mass lost : Nat)
    (branches : List (Nat × Nat))
    (cover : lost ≤ (branches.map Prod.snd).sum)
    (stop : B * (branches.map Prod.fst).sum ≤ (B-A) * mass)
    (child : ∀ u ∈ branches, B^j * u.2 ≤ (B-A)^j * u.1) :
    B^(j+1)*lost ≤ (B-A)^(j+1)*mass := by
  have sum (xs : List (Nat × Nat))
      (h : ∀ u ∈ xs, B^j * u.2 ≤ (B-A)^j * u.1) :
      B^j * (xs.map Prod.snd).sum ≤ (B-A)^j * (xs.map Prod.fst).sum := by
    induction xs with
    | nil => simp
    | cons u t ih =>
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (h _ (by simp)) (ih (fun z hz => h _ (by simp [hz])))
  have a := Nat.le_trans (Nat.mul_le_mul_left (B^j) cover) (sum _ child)
  rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_comm (B^j),Nat.mul_assoc,
    Nat.mul_assoc ((B-A)^j)]
  apply Nat.le_trans (Nat.mul_le_mul_left B a)
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ stop
end LinearMatroid.ReleaseWitness

namespace LinearMatroid.ReleaseWitness
/-- Each large class consumes a packet of t+1 rows on birth. The first
summand reserves packets for live classes, the second for missed winners. -/
inductive Count (r t : Nat) : Nat → Nat → Nat → Prop
  | start : Count r t 0 0 0
  | birth {live misses spent n} : Count r t live misses spent →
      t < n → spent + n ≤ r → Count r t (live+1) misses (spent+n)
  | close {live misses spent} : Count r t (live+1) misses spent →
      Count r t live (misses+1) spent

theorem sharp {r t live misses spent : Nat} (h : Count r t live misses spent) :
    (live+misses)*(t+1) ≤ spent ∧ spent ≤ r := by
  induction h with
  | start => simp
  | birth _ a b ih =>
    rw [Nat.add_right_comm _ 1, Nat.succ_mul]
    omega
  | close _ ih =>
    rw [Nat.add_right_comm _ 1] at ih
    rw [← Nat.add_assoc]
    exact ih
end LinearMatroid.ReleaseWitness
