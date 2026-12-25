import LinearMatroid.SplitTotal

namespace LinearMatroid.Runnable.TerminalPartition

private theorem scan_value {r : List Nat → Nat} (law : Lawful r) {w : Nat → Nat}
    (L : List Nat) (sorted : L.Pairwise (fun x y => w x < w y)) (a C : List Nat) :
    ∃ b, forIn L (a,C) (scan r) = (pure b : Prog _) ∧
      ∀ x, x ∈ b.1 ↔ x ∈ a ∨ (x ∈ L ∧ Wins r w C L x) := by
  induction L generalizing a C with
  | nil => exact ⟨(a,C),by rw [List.forIn_nil],by simp⟩
  | cons z L ih =>
    obtain ⟨lo, tail⟩ := List.pairwise_cons.mp sorted
    have head : Wins r w C (z :: L) z ↔ r C < r (z :: C) := by
      have e : below w (z :: L) z = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hm
        · simp
        simp [Nat.not_lt_of_ge (Nat.le_of_lt (lo x hm))]
      simp [Wins, e, gain]
    have rest (x) (hx : x ∈ L) :
        below w (z :: L) x ++ C = z :: (below w L x ++ C) := by
      simp [below,lo x hx]
    rw [List.forIn_cons]
    unfold scan
    split
    next hz =>
      obtain ⟨b,eq,hb⟩ := ih tail (z :: a) (z :: C)
      refine ⟨b,eq,?_⟩
      intro x
      rw [hb,List.mem_cons,List.mem_cons]
      have later (hx : x ∈ L) : Wins r w C (z :: L) x ↔ Wins r w (z :: C) L x := by
        unfold Wins
        rw [rest x hx,gain_congr law (A := z :: (below w L x ++ C))
          (B := below w L x ++ z :: C) x (by intro y; simp; grind)]
      grind
    next hz =>
      obtain ⟨b,eq,hb⟩ := ih tail a C
      refine ⟨b,eq,?_⟩
      intro x
      rw [hb,List.mem_cons]
      have later (hx : x ∈ L) : Wins r w C (z :: L) x ↔ Wins r w C L x := by
        unfold Wins
        rw [rest x hx,show z :: (below w L x ++ C) = [z] ++ (below w L x ++ C) from rfl,
          strip_loops law (C := C) x (fun _ h => List.mem_append_right _ h) [z]
            (by simpa [gain] using hz)]
      grind

theorem finish_value {r : List Nat → Nat} (law : Lawful r) {w : Nat → Nat}
    {lt : Nat → Nat → Bool} (ord : ∀ x y, lt x y = decide (w x < w y))
    (inj : ∀ a b, w a = w b → a = b) (t : List Nat × List Nat) (nd : t.2.Nodup)
    (a : List Nat) : ∃ b, (finishOne r t a).val lt = .yield b ∧
      ∀ x, x ∈ b ↔ x ∈ a ∨ (x ∈ t.2 ∧ Wins r w t.1 t.2 x) := by
  obtain ⟨perm, sorted⟩ := sorted_sample ord inj nd
  obtain ⟨b,eq,hb⟩ := scan_value law _ sorted a t.1
  refine ⟨b.1,?_,?_⟩
  · unfold finishOne
    rw [val_bind]
    simp only [eq,val_bind,val_pure]
  intro x
  rw [hb,perm.mem_iff]
  unfold Wins
  rw [gain_congr law (A := below w ((sortM t.2.length t.2).val lt) x ++ t.1)
    (B := below w t.2 x ++ t.1) x (by intro y; simp [below,perm.mem_iff])]

end LinearMatroid.Runnable.TerminalPartition
