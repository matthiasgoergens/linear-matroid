import LinearMatroid.ChainClaims

namespace LinearMatroid.ClaimBatches
open ChainClaims Classical
noncomputable section
variable {α β : Type}

/-- Total incidences between records and signed targets. -/
def incidences (rs : List α) (ts : List β) (hit : α → β → Prop) :=
  (rs.map fun r => count ts (hit r)).sum

theorem column (rs : List α) (ts : List β) (t : β) (hit : α → β → Prop) :
    incidences rs (t::ts) hit =
      count rs (fun r => hit r t) + incidences rs ts hit := by
  induction rs with
  | nil => simp [incidences,count]
  | cons r rs ih =>
    unfold incidences count at *
    by_cases b : hit r t <;> simp [b] at * <;> omega

/-- At least m/8 live signs per surviving record, at most 2m columns. -/
theorem popular (rs : List α) (ts : List β) (hit : α → β → Prop) (m : Nat)
    (pos : 0 < m) (live : 0 < rs.length) (size : ts.length ≤ 2*m)
    (dense : ∀ r ∈ rs, m ≤ 8 * count ts (hit r)) :
    ∃ t ∈ ts, rs.length ≤ 16 * count rs (fun r => hit r t) := by
  have lower (l : List α) (sub : l ⊆ rs) :
      l.length * m ≤ 8 * incidences l ts hit := by
    induction l with
    | nil => simp
    | cons r l ih =>
      have a := ih fun _ h => sub (.tail _ h)
      have b := dense r (sub (.head _))
      simp only [incidences,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
      omega
  apply Classical.byContradiction
  intro bad
  have upper (l : List β) (sub : l ⊆ ts) :
      16 * incidences rs l hit ≤ (rs.length - 1) * l.length := by
    induction l with
    | nil =>
      have zero : incidences rs [] hit = 0 := by
        unfold incidences
        suffices ∀ s : List α, (s.map fun r => count [] (hit r)).sum = 0 from this rs
        intro s
        induction s with
        | nil => rfl
        | cons x l h => simp [count] at *; exact h
      simp [zero]
    | cons t l ih =>
      have a := ih fun _ h => sub (.tail _ h)
      have b : ¬ rs.length ≤ 16 * count rs (fun r => hit r t) :=
        fun h => bad ⟨t,sub (.head _),h⟩
      rw [column,List.length_cons,Nat.mul_succ]
      omega
  have a := lower rs fun _ h => h
  have b := Nat.le_trans (upper ts fun _ h => h) (Nat.mul_le_mul_left _ size)
  have nonzero := Nat.mul_le_mul_right m (show 1 ≤ rs.length from live)
  rw [Nat.one_mul] at nonzero
  rw [Nat.mul_left_comm, Nat.sub_mul,Nat.one_mul] at b
  omega

theorem active {m retired initial current : Nat} (keep : m ≤ 4*initial)
    (running : 8*retired < m) (loss : initial ≤ current + retired) :
    m ≤ 8*current := by omega

theorem failure {population pool removed next q : Nat}
    (big : population ≤ 16*pool) (cut : pool ≤ q*removed)
    (drop : next + removed ≤ population) :
    16*q*next + population ≤ 16*q*population := by
  have h := Nat.mul_le_mul_left (16*q) drop
  rw [Nat.mul_add,Nat.mul_assoc 16 q removed] at h
  omega

/-- Twice the expected error with fair completion, and worst-case error
with arbitrary completion. Earlier errors are confined to earlier blanks. -/
theorem stop {m retired known remaining blanks past errors : Nat}
    (sparse : 4*known < m) (running : 8*retired < m)
    (partition : retired + remaining = m) (cover : remaining ≤ blanks + known)
    (prior : Nat) (early : errors ≤ prior + retired)
    (total : prior + m ≤ past + blanks + known) :
    7*remaining ≤ 10*blanks ∧
    2*errors + remaining ≤ 2*(past + blanks) ∧
    3*(errors + remaining) ≤ 4*(past + blanks) := by omega

/-- Charge stage i by m*(C+i), using a dyadic envelope in the paper. -/
theorem geometric {m next c : Nat} (shrink : 8*next ≤ 7*m) :
    m*c + next*(8*(c+1)+56) ≤ m*(8*c+56) := by
  have a := Nat.mul_le_mul_right c shrink
  rw [Nat.mul_assoc,Nat.mul_assoc] at a
  simp only [Nat.mul_add,Nat.mul_left_comm m 8,Nat.mul_left_comm next 8]
  omega
end
end LinearMatroid.ClaimBatches
