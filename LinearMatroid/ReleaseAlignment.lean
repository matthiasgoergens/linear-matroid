import LinearMatroid.RankPath

/-! Measuring the prefix distance of a release path using ranks only.
The list t contains a cheap suffix of the expensive-first scan. -/
namespace LinearMatroid.ReleaseAlignment
open LocalOrder Classical
noncomputable section
variable {α : Type}

def missed (M : Rank α) (A C : Mask α) (x : α) (t : List α) :=
  takeItem M A x t ∧ ¬ pick M C A x t

theorem prefixLoss (M : Rank α) (A C : Mask α) (t : List α) :
    tally (missed M A C) t + M.r (pool C A t) =
      M.r C + M.r (seen A t) := by
  have price := greedy_rank M A t
  have partition : tally (missed M A C) t + tally (pick M C A) t =
      tally (takeItem M A) t := by
    clear price
    induction t with
    | nil => simp [tally]
    | cons x s ih =>
      by_cases y : pick M C A x s
      · have w : takeItem M A x s :=
          ⟨y.1,Rank.smaller (fun _ h => Or.inr h) y.2⟩
        simp [tally,missed,y,w]; omega
      · by_cases w : takeItem M A x s <;> simp [tally,missed,y,w] <;> omega
  have := total M C A t
  omega

/-- A completion at a sampled rank makes the whole prefix exact. -/
theorem aligned (M : Rank α) (A C : Mask α) (t : List α)
    (complete : M.r (pool C A t) = M.r C + M.r (seen A t)) :
    tally (missed M A C) t = 0 := by
  have := prefixLoss M A C t
  omega

/-- As the reference contraction shrinks, older misses cannot grow. -/
theorem shrink (M : Rank α) (A : Mask α) {D C : Mask α} (h : Sub D C)
    (t : List α) :
    tally (missed M A D) t ≤ tally (missed M A C) t := by
  induction t with
  | nil => simp [tally]
  | cons x s ih =>
    have imp : missed M A D x s → missed M A C x s :=
      fun y => ⟨y.1,fun p => y.2 (RankPath.persist M h A x s p)⟩
    simp only [tally]
    split <;> split <;> first | omega | grind

/-- The cost between checkpoints is at most half the gap when
both endpoint losses vanish. -/
theorem between (i k j a b d : Nat)
    (left : d + i ≤ a + k) (right : d + k ≤ b + j) :
    2*d + i ≤ a + b + j := by omega

private theorem mono (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    {S T : Mask α} (h : Sub S T) : M.r S ≤ M.r T := by
  have := RankPath.count M xs full h
  omega

private theorem augment (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (B S : Mask α) (lt : M.r S < M.r B) :
    ∃ x, B x ∧ M.r S < M.r (add x S) := by
  apply Classical.byContradiction
  intro no
  have zero (ys : List α) : tally (pick M S B) ys = 0 := by
    induction ys with
    | nil => rfl
    | cons x t ih =>
      have h : ¬ pick M S B x t :=
        fun p => no ⟨x,p.1,Rank.smaller (fun _ a => Or.inl a) p.2⟩
      simp [tally,h,ih]
  have a := total M S B xs
  have b := mono M xs full (show Sub B (pool S B xs) from
    fun x p => .inr ⟨full x,p⟩)
  have := zero xs
  omega

/-- Extend E inside B to target rank m while making Q span together
with the extension. No compatibility of different E choices is required. -/
theorem fill (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (B A : Mask α) (ba : Sub B A) (spanB : M.r B = M.r A)
    (q : List α) (m h : Nat) (mh : m+h = M.r A)
    (E : Mask α) (eb : Sub E B) (small : M.r E ≤ m)
    (room : M.r E + h ≤ M.r (pool E A q)) :
    ∃ C, Sub E C ∧ Sub C B ∧ M.r C = m ∧ M.r (pool C A q) = M.r A := by
  have cap : M.r (pool E A q) ≤ M.r A :=
    mono M xs full (fun x p => p.elim (fun e => ba x (eb x e)) And.right)
  by_cases stop : M.r E = m
  · exact ⟨E,fun _ p => p,eb,stop,by omega⟩
  have step : ∃ x, B x ∧ M.r E < M.r (add x E) ∧
      M.r (add x E) + h ≤ M.r (pool (add x E) A q) := by
    by_cases done : M.r (pool E A q) = M.r A
    · obtain ⟨x,b,u⟩ := augment M xs full B E (by omega)
      have v := mono M xs full (show Sub (pool E A q) (pool (add x E) A q)
        from fun _ p => Or.imp_left Or.inr p)
      have := M.step x E
      exact ⟨x,b,u,by omega⟩
    · obtain ⟨x,b,u⟩ := augment M xs full B (pool E A q) (by omega)
      have e : pool (add x E) A q = add x (pool E A q) := by
        funext y; simp [pool,add,or_assoc]
      have := M.step x E
      exact ⟨x,b,Rank.smaller (fun _ a => Or.inl a) u,by rw [e]; omega⟩
  obtain ⟨x,b,u,v⟩ := step
  have next : Sub (add x E) B := by
    intro y p
    exact p.elim (fun eq => eq.symm ▸ b) (eb y)
  have := M.step x E
  obtain ⟨C,a,c,d,f⟩ := fill M xs full B A ba spanB q m h mh (add x E)
    next (by omega) v
  exact ⟨C,fun y p => a y (Or.inr p),c,d,f⟩
termination_by m - M.r E

/-- Some release of h rows catches at least h minus the initial
rank gap among the next h winners. Counts use nested cheap suffixes. -/
theorem window (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (B A : Mask α) (ba : Sub B A) (spanB : M.r B = M.r A)
    (p more : List α) (E : Mask α) (eb : Sub E B) (h : Nat)
    (width : M.r E + h ≤ M.r (seen A (more ++ p))) :
    ∃ C, Sub E C ∧ Sub C B ∧ M.r C + h = M.r A ∧
      tally (pick M C A) (more ++ p) = h ∧
      tally (pick M C A) p + M.r E ≤ M.r (pool E A p) := by
  have a := mono M xs full (show Sub (seen A (more ++ p)) A from fun _ u => u.2)
  have b := mono M xs full (show Sub (seen A (more ++ p)) (pool E A (more ++ p))
    from fun _ u => Or.inr u)
  obtain ⟨C,e,c,d,f⟩ := fill M xs full B A ba spanB (more ++ p)
    (M.r A - h) h (by omega) E eb (by omega) (by omega)
  have t := total M C A (more ++ p)
  have u := total M E A p
  have v := Freeze.marginal M e A p
  exact ⟨C,e,c,by omega,by omega,by omega⟩

end
end LinearMatroid.ReleaseAlignment
