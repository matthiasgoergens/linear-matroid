import LinearMatroid.PacketCrossing

/-! Local charges at one node form a coindependent row set. -/
namespace LinearMatroid.PacketRows
open InversionMatch PacketCrossing
variable {α : Type} {p q : Order α} {x y u z : α} {i : Nat}

/-- An earlier charged row appearing in the Q prefix must have been
    charged in an earlier packet, so it is earlier in P as well. -/
theorem ordered (T : Pass p q) (a : T.hit i x y) (b : T.hit i u z)
    (same : T.node i y = T.node i z)
    (rev : q.pos z < q.pos u) (early : q.pos u < q.pos y)
    (whole : T.key (i+1) z = T.key (i+1) y → T.node i u = T.node i z) :
    p.pos u < p.pos x := by
  have ne : T.key (i+1) z ≠ T.key (i+1) y := fun eq => T.exterior b rev (whole eq)
  have le := T.localOrder i y z a.1 same (Nat.lt_trans rev early)
  have lt : T.key (i+1) z < T.key (i+1) y := by
    apply Nat.lt_of_not_ge
    intro h
    have := T.separate i y z a.1 same (Nat.lt_of_le_of_ne h (Ne.symm ne))
    have := T.down i z a.1
    omega
  exact Nat.lt_of_lt_of_le (Nat.lt_trans b.2.2 (T.separate i z y b.1 same.symm lt)) a.2.1

/-- The complement of the charged rows still spans. Apply in the
    local minor, including any preliminary contractions. -/
theorem span (M : Rank α) (R : Mask α)
    (dots : ∀ x, R x → ∃ y, dot M p q x y ∧ ¬ R y ∧
      ∀ u, R u → q.pos u < q.pos y → p.pos u < p.pos x) :
    M.r (fun t => ¬ R t) = M.r (fun _ => True) := by
  let S (j : Nat) : Mask α := fun t => ¬ R t ∨ p.pos t < j
  have step (j : Nat) : M.r (S (j+1)) = M.r (S j) := by
    by_cases h : ∃ x, R x ∧ p.pos x = j
    · obtain ⟨x,hx,e⟩ := h
      obtain ⟨y,d,ny,before⟩ := dots x hx
      have sub : Sub (rect p q x (q.pos y + 1)) (S j) := by
        intro u hu
        by_cases r : R u
        · right
          rcases hu with a | a
          · omega
          have ne : q.pos u ≠ q.pos y := by
            intro eq
            exact ny (q.inj eq ▸ r)
          have := before u r (by omega)
          omega
        · exact Or.inl r
      have eq : S (j+1) = add x (S j) := by
        funext t
        have : t = x ↔ p.pos t = j := ⟨fun f => f ▸ e, fun f => p.inj (f.trans e.symm)⟩
        by_cases r : R t <;> simp [S,add,this,r] <;> omega
      rw [eq]
      exact Nat.le_antisymm (Nat.le_of_not_gt fun hh => d.2 (Rank.smaller sub hh)) (M.step x _).1
    · have eq : S (j+1) = S j := by
        funext t
        have : R t → p.pos t ≠ j := fun r f => h ⟨t,r,f⟩
        by_cases r : R t
        · have := this r
          simp [S,r]; omega
        · simp [S,r]
      rw [eq]
  have all (j : Nat) : M.r (S j) = M.r (S 0) := by
    induction j with
    | zero => rfl
    | succ j ih => exact (step j).trans ih
  have a := all p.size
  rw [show S p.size = fun _ => True by funext t; simp [S,p.bound],
      show S 0 = fun t => ¬ R t by funext t; simp [S]] at a
  exact a.symm

end LinearMatroid.PacketRows
