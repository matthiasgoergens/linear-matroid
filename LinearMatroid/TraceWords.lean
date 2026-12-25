import LinearMatroid.SplitRun

/-! Replay stores only the bits asked of each unforced label.
The association list can contain duplicate keys in these lemmas. -/
namespace LinearMatroid.Runnable.TraceWords

private theorem lookup_map (ws : List (Nat × List Bool)) (x y : Nat) (b : Bool) :
    (ws.map (fun p => if p.1 == y then (p.1, p.2 ++ [b]) else p)).lookup x =
      (ws.lookup x).map (fun w => if x == y then w ++ [b] else w) := by
  induction ws with
  | nil => rfl
  | cons p ws ih =>
    obtain ⟨k,v⟩ := p
    by_cases e : x = k
    · subst k
      by_cases h : x = y <;> simp [h]
    · have ne : (x == k) = false := by simp [e]
      by_cases h : k = y
      · subst y
        simpa [List.lookup_cons, ne] using ih
      · simpa [h, List.lookup_cons, ne] using ih

theorem lookup_addBit (ws : List (Nat × List Bool)) (x y : Nat) (b : Bool) :
    ((addBit ws y b).lookup x).getD [] =
      (ws.lookup x).getD [] ++ (if y == x then [b] else []) := by
  unfold addBit
  split
  next h =>
    rw [lookup_map]
    by_cases e : y = x
    · subst y
      cases eq : ws.lookup x with
      | none =>
        obtain ⟨p,hp,hx⟩ := List.any_eq_true.mp h
        have := List.lookup_eq_none_iff.mp eq p hp
        simp at this hx
        exact (this hx.symm).elim
      | some w => simp
    · simp [e, Ne.symm e]
  next h =>
    by_cases e : y = x
    · subst y
      have eq : ws.lookup x = none := by
        apply List.lookup_eq_none_iff.mpr
        intro p hp
        simp only [bne_iff_ne]
        intro e
        exact h (List.any_eq_true.mpr ⟨p, hp, by simp [e]⟩)
      simp [eq]
    · have ne : (x == y) = false := by simp [Ne.symm e]
      simp [List.lookup_cons, e, ne]

theorem fold_word (qs : List ((Nat × Nat) × Bool)) (ws : List (Nat × List Bool)) (x : Nat) :
    (((qs.foldl (fun acc q => addBit acc q.1.1 q.2) ws).lookup x).getD []) =
      (ws.lookup x).getD [] ++ (qs.filter (fun q => q.1.1 == x)).map Prod.snd := by
  induction qs generalizing ws with
  | nil => simp
  | cons q qs ih =>
    rw [List.foldl_cons, ih, lookup_addBit]
    by_cases h : q.1.1 = x <;> simp [h]

theorem word (qs : List (Nat × Nat)) (p : List Bool) (unit x : Nat) :
    (Cand.mk p ((qs.zip p).foldl (fun ws q => addBit ws q.1.1 q.2) []) unit).word x =
      ((qs.zip p).filter (fun q => q.1.1 == x)).map Prod.snd := by
  simp [Cand.word, fold_word]

theorem word_append (qs rs : List (Nat × Nat)) (p t : List Bool) (unit x : Nat)
    (h : qs.length = p.length) :
    (Cand.mk (p ++ t)
      (((qs ++ rs).zip (p ++ t)).foldl (fun ws q => addBit ws q.1.1 q.2) []) unit).word x =
      (Cand.mk p ((qs.zip p).foldl (fun ws q => addBit ws q.1.1 q.2) []) unit).word x ++
      (Cand.mk t ((rs.zip t).foldl (fun ws q => addBit ws q.1.1 q.2) []) unit).word x := by
  rw [word, word, word, List.zip_append h, List.filter_append, List.map_append]

/-- The first request following the shared history is for x. The
candidate thus specifies at least one more bit for x than the public log. -/
theorem word_next (qs rs : List (Nat × Nat)) (p t : List Bool) (unit x d : Nat) (b : Bool)
    (h : qs.length = p.length) :
    (Cand.mk (p ++ b :: t)
      (((qs ++ (x,d) :: rs).zip (p ++ b :: t)).foldl
        (fun ws q => addBit ws q.1.1 q.2) []) unit).word x =
      ((qs.zip p).filter (fun q => q.1.1 == x)).map Prod.snd ++
      b :: ((rs.zip t).filter (fun q => q.1.1 == x)).map Prod.snd := by
  rw [word_append _ _ _ _ _ _ h, word, word]
  simp

end LinearMatroid.Runnable.TraceWords
