import LinearMatroid.RankCount
import LinearMatroid.Sync

/-!
The input identifiers are distinct and w supplies the strict order of
occurrences. The output labels in the heap semantics are their images under
w. This is a specification map, not an instruction to sort the input.
-/
namespace LinearMatroid.Residual

theorem raw_eq (p : Nat → Bool) (s : Word) (q : Nat) :
    run p s q = Sync.raw p s q := by
  induction s generalizing q with
  | nil => rfl
  | cons a s ih => cases a <;> exact ih _

theorem raw_low (w : Nat → Nat) (s : Word) (t : Nat) :
    run (below t ∘ w) s 0 = Sync.low t (Sync.run [] (Sync.asOps w s)).live := by
  rw [raw_eq, Sync.raw_run]
  rfl

/-- The threshold gap is precisely final membership in the reference heap. -/
theorem wins_live (w : Nat → Nat) (s : Word) (x : Nat) :
    wins w s x ↔ w x ∈ (Sync.run [] (Sync.asOps w s)).live := by
  unfold wins
  rw [raw_low, raw_low, Sync.low_succ, ← List.count_pos_iff]
  omega

def masked (w : Nat → Nat) (s : Word) (ans : Nat → Bool) : Sync.Contents :=
  ⟨((keys s).filter ans).map w, ((keys s).filter (fun x => !(ans x))).map w⟩

private theorem mask_counts (w : Nat → Nat) (xs : List Nat) (ans : Nat → Bool) (t : Nat) :
    Sync.low t ((xs.filter ans).map w) = xs.countP (fun x => ans x && decide (w x < t)) ∧
    Sync.low t ((xs.filter ans).map w) + Sync.low t ((xs.filter (fun x => !(ans x))).map w) =
      Sync.low t (xs.map w) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : ans x <;> by_cases e : w x < t <;>
      simp [h, e, ih.1] at * <;> omega

private theorem heap_counts (w : Nat → Nat) (s : Word) (t : Nat) (a : Sync.Contents) :
    let b := (Sync.asOps w s).foldl Sync.step a
    Sync.low t b.live + Sync.low t b.deleted =
      Sync.low t a.live + Sync.low t a.deleted + Sync.low t ((keys s).map w) := by
  induction s generalizing a with
  | nil => simp [Sync.asOps]
  | cons op s ih =>
    cases op with
    | some x =>
      specialize ih (Sync.step a (.ins (w x)))
      simp only [Sync.asOps, List.map_cons, List.foldl_cons, keys_insert,
        Sync.step, Sync.low_cons] at *
      omega
    | none =>
      specialize ih (Sync.step a .pop)
      simp only [Sync.asOps, List.map_cons, List.foldl_cons, keys_pop,
        Sync.step, Sync.low_app] at *
      have := Sync.low_cut a.live 1 t
      omega

/-- A correct survivor mask yields both bags of the actual labelled heap.
The complement includes only successful pops, even on words with underflows. -/
theorem masked_correct {s : Word} {w : Nat → Nat} {ans : Nat → Bool}
    (nd : (keys s).Nodup) (hw : ∀ x y, w x = w y → x = y)
    (ha : ∀ x ∈ keys s, ans x = true ↔ wins w s x) :
    Sync.Same (masked w s ans) (Sync.run [] (Sync.asOps w s)) := by
  have live (t : Nat) : Sync.low t (masked w s ans).live =
      Sync.low t (Sync.run [] (Sync.asOps w s)).live := by
    rw [← raw_low, ← rank_histogram nd hw ha]
    exact (mask_counts w (keys s) ans t).1
  refine ⟨Sync.perm_of_low live, Sync.perm_of_low ?_⟩
  intro t
  have full := heap_counts w s t ⟨[], []⟩
  have part := (mask_counts w (keys s) ans t).2
  specialize live t
  simp only [Sync.run, masked, Sync.low_nil] at *
  omega

end LinearMatroid.Residual
