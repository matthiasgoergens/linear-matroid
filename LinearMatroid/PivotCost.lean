import Std

/-! Sorting forced by the two pivot tests in a balanced uniform block.
Pad the plan by pairing unused rows and columns. Erase any pair hit
by the cover, even when only one endpoint was hit. -/
namespace LinearMatroid.PivotCost

abbrev Pair := Nat × Nat

def follows (p q : Pair) := q.1 < p.1 ∧ p.2 < q.2

/-- Only retain the tail rectangle of the separation test. -/
def passes (p : Pair) (ps : List Pair) :=
  (∀ q ∈ ps, follows p q) ∨ (∀ y ∈ ps, ∀ z ∈ ps, y.1 < z.2)

def tested : Nat → List Pair → Prop
  | 0, _ => True
  | _+1, [] => False
  | l+1, p::ps => passes p ps ∧ tested l ps

def covered (hit : Pair → Bool) : Nat → List Pair → Prop
  | 0, _ => True
  | _+1, [] => False
  | l+1, p::ps => (hit p = false → passes p (ps.filter (fun q => !hit q))) ∧
      covered hit l ps

theorem erase (hit : Pair → Bool) {l : Nat} {ps : List Pair} (h : covered hit l ps) :
    tested ((ps.take l).filter (fun p => !hit p)).length
      (ps.filter (fun p => !hit p)) := by
  induction l generalizing ps with
  | zero => simp [tested]
  | succ l ih =>
    cases ps with
    | nil => simp [covered] at h
    | cons p ps =>
      rw [covered] at h
      have tail := ih h.2
      cases hp : hit p
      · simp only [List.take_succ_cons, List.filter_cons, hp, Bool.not_false,
          ↓reduceIte, List.length_cons, tested]
        exact ⟨h.1 hp, tail⟩
      · simpa [List.take_succ_cons, hp] using tail

theorem sorted {m l t : Nat} {ps : List Pair} (h : tested l ps) (len : m ≤ l)
    (rows : m ≤ (ps.filter (fun p => decide (t ≤ p.1))).length)
    (cols : m ≤ (ps.filter (fun p => decide (p.2 < t))).length) :
    (ps.take m).Pairwise follows := by
  induction m generalizing l ps with
  | zero => simp
  | succ m ih =>
    cases l with
    | zero => omega
    | succ l =>
      cases ps with
      | nil => simp at rows
      | cons p ps =>
        rw [tested] at h
        have r : m ≤ (ps.filter (fun p => decide (t ≤ p.1))).length := by
          simp only [List.filter_cons] at rows
          split at rows <;> (try simp_all only [List.length_cons]) <;> omega
        have c : m ≤ (ps.filter (fun p => decide (p.2 < t))).length := by
          simp only [List.filter_cons] at cols
          split at cols <;> (try simp_all only [List.length_cons]) <;> omega
        rw [List.take_succ_cons, List.pairwise_cons]
        refine ⟨?_, ih h.2 (by omega) r c⟩
        intro q hq
        rcases h.1 with a | a
        · exact a q (List.mem_of_mem_take hq)
        have pos : 0 < m := by
          apply Nat.pos_of_ne_zero; intro e
          simp [e] at hq
        obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_le pos r)
        obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_le pos c)
        simp at hy hz
        have := a y hy.1 z hz.1
        omega

private theorem loss (hit f : Pair → Bool) (ps : List Pair) :
    (ps.filter f).length ≤ ((ps.filter (fun p => !hit p)).filter f).length +
      (ps.filter hit).length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.filter_filter] at ih
    cases h : hit p <;> cases g : f p <;> simp [h,g] <;> omega

private theorem prefixBound (hit : Pair → Bool) (ps : List Pair) (l : Nat)
    (hl : l ≤ ps.length) :
    l ≤ ((ps.take l).filter (fun p => !hit p)).length + (ps.filter hit).length := by
  induction l generalizing ps with
  | zero => omega
  | succ l ih =>
    cases ps with
    | nil => simp at hl
    | cons p ps =>
      have := ih ps (by simpa using hl)
      cases h : hit p <;> simp [h] <;> omega

theorem forced (hit : Pair → Bool) {k l c t : Nat} {ps : List Pair}
    (h : covered hit l ps) (hl : l ≤ ps.length) (hc : (ps.filter hit).length ≤ c)
    (rows : k ≤ (ps.filter (fun p => decide (t ≤ p.1))).length)
    (cols : k ≤ (ps.filter (fun p => decide (p.2 < t))).length) :
    let s := (ps.filter (fun p => !hit p)).take (min k l - c)
    s.length = min k l - c ∧ s.Pairwise follows := by
  have a := prefixBound hit ps l hl
  have b := loss hit (fun p => decide (t ≤ p.1)) ps
  have d := loss hit (fun p => decide (p.2 < t)) ps
  have e := List.length_filter_le (fun p : Pair => decide (t ≤ p.1))
    (ps.filter (fun p => !hit p))
  constructor
  · simp only [List.length_take]; omega
  · exact sorted (t := t) (erase hit h) (by omega) (by omega) (by omega)

/-- Cross-block pivots. Count from either side of a block. At the
i-th uncovered removal (zero based), a and b are cumulative removals
including the current pivot on this side and the opposite side.
The two counts may differ by w. If no reciprocal order is imposed,
the separation rectangle requires one side to have run out of bad
labels. The opposite endpoint need not be uncovered. -/
theorem drift {k l u v w : Nat} (before : Nat → Nat → Prop)
    (step : ∀ i j, i < j → j + u < l →
      ∃ a b : Nat, a ≤ i + 1 + u ∧ b ≤ a + w ∧
        (before i j ∨ k ≤ i + 1 + u ∨ k ≤ b + v))
    (i j : Nat) (h : i < j) (hj : j < min k l - (u + v + w)) :
    before i j := by
  obtain ⟨a,b,ha,hb,test⟩ := step i j h (by omega)
  rcases test with done | _ | _
  · exact done
  · omega
  · omega

end LinearMatroid.PivotCost
