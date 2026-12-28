import LinearMatroid.Cover
import LinearMatroid.CrossTests

/-! The circuit/cocircuit test and posterior counting in
notes/batches/COCIRCUIT_PROBE.md. Lists allow repeated scenarios. -/
namespace LinearMatroid.CocircuitProbe
open Classical CrossTests
noncomputable section
variable {α β : Type}

/-- A set spanning x hits the cocircuit obtained from a hyperplane
missing x. Use either the true circuit or the hypothetical one. -/
theorem hit (M : Rank α) (x : α) (S H : Mask α)
    (spans : M.r (add x S) = M.r S)
    (miss : M.r H < M.r (add x H)) :
    ∃ i, S i ∧ ¬ H i := by
  apply Classical.byContradiction
  intro h
  have sub : Sub S H := fun i hi => Classical.byContradiction fun hn => h ⟨i,hi,hn⟩
  have := Rank.smaller sub miss
  omega

/-- A true blocker not in the initial segment of the cocircuit lies
inside the raw bracket. Lower slots come after their left boundary. -/
theorem interior (lo li lj tj ti hi : Nat)
    (a : lo < li) (b : li ≤ lj) (c : lj ≤ tj)
    (e : tj < ti) (f : ti < hi) : lo < tj ∧ tj < hi := by omega

def pairs (P : α → β → Prop) (xs : List α) (ys : List β) :=
  (xs.map fun a => count (P a) ys).sum

theorem transpose (P : α → β → Prop) (xs : List α) (ys : List β) :
    pairs P xs ys = pairs (fun a b => P b a) ys xs := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [pairs, count] at *
                      omega
  | cons x xs ih =>
    have step (zs : List β) :
        pairs (fun a b => P b a) zs (x::xs) =
        count (P x) zs + pairs (fun a b => P b a) zs xs := by
      induction zs with
      | nil => simp [pairs,count]
      | cons z zs hz =>
        simp only [pairs,count,List.map_cons,List.sum_cons] at *
        omega
    rw [step, ← ih]
    simp [pairs]

theorem rowBound (R : α → β → Prop) (xs : List α) (ys : List β)
    (k : Nat) (bound : ∀ i ∈ xs, count (R i) ys ≤ k) :
    pairs R xs ys ≤ xs.length * k := by
  induction xs with
  | nil => simp [pairs]
  | cons i xs ih =>
    have h := bound i (by simp)
    have u := ih (fun j hj => bound j (by simp [hj]))
    simp only [pairs,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul, Nat.one_mul] at *
    omega

/-- One fundamental cocircuit has posterior winner mass at most k,
given the bound k per winner on the number of rows containing it. -/
theorem cheapRow (R : α → β → Prop) (rows : List α) (wins : List β)
    (k samples : Nat) (nonempty : 0 < rows.length)
    (size : wins.length = rows.length * samples)
    (col : ∀ j ∈ wins, count (fun i => R i j) rows ≤ k) :
    ∃ i ∈ rows, count (R i) wins ≤ k * samples := by
  have h := rowBound (fun j i => R i j) wins rows k col
  rw [transpose, size, Nat.mul_assoc, Nat.mul_comm samples k] at h
  apply Classical.byContradiction
  intro no
  have bad : ∀ i ∈ rows, k*samples < count (R i) wins :=
    fun i hi => Nat.lt_of_not_ge fun le => no ⟨i,hi,le⟩
  have lower : ∀ xs : List α, (∀ i ∈ xs, k*samples < count (R i) wins) →
      xs.length * (k*samples + 1) ≤ pairs R xs wins := by
    intro xs
    induction xs with
    | nil => simp [pairs]
    | cons i xs ih =>
      intro a
      have b := a i (by simp)
      have c := ih (fun j hj => a j (by simp [hj]))
      simp only [pairs,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
      omega
  have v := lower rows bad
  rw [Nat.mul_add, Nat.mul_one] at v
  change pairs R rows wins ≤ rows.length * (k*samples) at h
  omega

/-- Union bound for the short circuit test and for the first labels
of the cocircuit. -/
theorem unionBound (R : α → β → Prop) (xs : List α) (ys : List β)
    (k : Nat) (bound : ∀ i ∈ xs, count (R i) ys ≤ k) :
    count (fun j => ∃ i ∈ xs, R i j) ys ≤ xs.length * k := by
  have h := rowBound R xs ys k bound
  rw [transpose] at h
  refine Nat.le_trans ?_ h
  clear h bound
  induction ys with
  | nil => simp [count, pairs]
  | cons j ys ih =>
    have pos : (if ∃ i ∈ xs, R i j then 1 else 0) ≤ count (fun i => R i j) xs := by
      split
      · rename_i hex
        obtain ⟨i,hi,hij⟩ := hex
        clear ih
        induction xs with
        | nil => contradiction
        | cons z zs iz =>
          simp only [List.mem_cons] at hi
          simp only [count,List.map_cons,List.sum_cons] at *
          rcases hi with rfl | hi
          · simp [hij]
          have := iz hi
          omega
      · omega
    simp only [count,pairs,List.map_cons,List.sum_cons] at *
    apply Nat.add_le_add _ ih
    split <;> split at pos <;> first | assumption | contradiction

/-- Prefix mass lost to scenarios with an early winner and to
neighbours of the winners is at most half. -/
theorem prefixMass (total early near good : Nat)
    (a : 4*early ≤ total) (b : 4*near ≤ total)
    (c : total ≤ early + near + good) : total ≤ 2*good := by omega

/-- For uniform selection the two conditional lower bounds on
incomparable partners sum to one more than the number of candidates. -/
theorem uniformCounts (n r pred succ others win lose : Nat)
    (partition : n = pred + succ + others + 1)
    (onWin : win + r + succ = n) (onLoss : lose + pred = r) :
    win + lose = others + 1 := by omega

/-- Uniform posterior dichotomy. If every pair disagrees on at most
q samples, one status of the focal label has mass at most q. -/
theorem uniformBias (w l a b m q : Nat) (counts : a+b = m+1)
    (rare : w*a + l*b ≤ m*q) : w ≤ q ∨ l ≤ q := by
  by_cases h : w ≤ q
  · exact .inl h
  by_cases j : l ≤ q
  · exact .inr j
  have lower := Nat.add_le_add
    (Nat.mul_le_mul_right a (show q+1 ≤ w by omega))
    (Nat.mul_le_mul_right b (show q+1 ≤ l by omega))
  rw [← Nat.mul_add, counts, Nat.mul_add, Nat.add_mul, Nat.mul_comm q m] at lower
  omega

/-- If a nonempty high group precedes the low group, some membership
is forced in every fixed-cardinality selection. -/
theorem uniformForced (r high wonHigh wonLow : Nat)
    (size : r = wonHigh + wonLow) (cap : wonHigh ≤ high)
    (before : wonLow > 0 → wonHigh = high) :
    (r ≤ high → wonLow = 0) ∧ (high ≤ r → wonHigh = high) := by omega

/-- Units have been cleared. c is at least 2h divided by the
frequency threshold. B includes tape costs, J, H(T) and linear terms. -/
theorem budget (V Z A B c : Nat)
    (charge : V ≤ A + c*Z) (info : 8*c*Z ≤ B + 4*V) :
    V ≤ 2*A + B := by
  rw [Nat.mul_assoc 8 c Z] at info
  omega
end
end LinearMatroid.CocircuitProbe
