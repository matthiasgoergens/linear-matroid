import LinearMatroid.InversionMatch

/-! Charge a promoted target to a single level of minimum-representative
packing. The hypotheses describe the proxy order, not a transcript
containing all its comparisons. -/
namespace LinearMatroid.PacketCrossing
open InversionMatch
variable {α : Type} {p q : Order α}

/-- Every spanning set for a proxy winner has a member no earlier
than the winner. If all members were originally earlier, we have
a reversed pair. -/
theorem witness (M : Rank α) (y : α) (S : Mask α)
    (winQ : win M q y) (span : M.r (add y S) = M.r S)
    (cheap : ∀ x, S x → p.pos x < p.pos y) :
    ∃ x, S x ∧ q.pos y < q.pos x := by
  apply Classical.byContradiction
  intro no
  have sub : Sub S (fun x => q.pos x < q.pos y) := by
    intro x hx
    have ne : q.pos x ≠ q.pos y := by
      intro eq
      have := cheap x hx
      rw [q.inj eq] at this
      omega
    have := show ¬q.pos y < q.pos x from fun lt => no ⟨x,hx,lt⟩
    omega
  have h := Rank.smaller (M := M) (x := y) sub winQ
  omega

structure Pass (p q : Order α) where
  stages : Nat
  key : Nat → α → Nat
  node : Nat → α → Nat
  start : ∀ x, key 0 x = p.pos x
  down : ∀ i x, i < stages → key (i+1) x ≤ key i x
  finish : ∀ x y, q.pos y < q.pos x → key stages y ≤ key stages x
  localOrder : ∀ i x y, i < stages → node i x = node i y →
    q.pos y < q.pos x → key i y ≤ key i x
  separate : ∀ i y z, i < stages → node i y = node i z →
    key (i+1) y < key (i+1) z → key i y < key (i+1) z

namespace Pass
variable (T : Pass p q)

def hit (i : Nat) (x y : α) : Prop :=
  i < T.stages ∧ T.key (i+1) y ≤ p.pos x ∧ p.pos x < T.key i y

theorem below (i : Nat) (x : α) (hi : i ≤ T.stages) :
    T.key i x ≤ p.pos x := by
  induction i with
  | zero => exact Nat.le_of_eq (T.start x)
  | succ i ih => exact Nat.le_trans (T.down i x hi) (ih (by omega))

theorem crossing (x y : α) (old : p.pos x < p.pos y) (rev : q.pos y < q.pos x) :
    ∃ i, T.hit i x y := by
  have h : T.key T.stages y ≤ p.pos x :=
    Nat.le_trans (T.finish x y rev) (T.below _ _ (Nat.le_refl _))
  suffices ∀ j, j ≤ T.stages → T.key j y ≤ p.pos x → ∃ i, T.hit i x y from
    this T.stages (Nat.le_refl _) h
  intro j
  induction j with
  | zero =>
    rw [T.start]
    omega
  | succ j ih =>
    intro b k
    by_cases prev : T.key j y ≤ p.pos x
    · exact ih (by omega) prev
    · exact ⟨j,b,k,Nat.lt_of_not_ge prev⟩

theorem exterior {x y : α} {i : Nat} (h : T.hit i x y) (rev : q.pos y < q.pos x) :
    T.node i x ≠ T.node i y := by
  intro eq
  have a := T.localOrder i x y h.1 eq rev
  have b := T.below i x (Nat.le_of_lt h.1)
  exact Nat.not_lt_of_ge (Nat.le_trans a b) h.2.2

/-- A packet loses at most cap minus one targets. -/
theorem moved {x y : α} {i : Nat} (h : T.hit i x y) :
    T.key (i+1) y < T.key i y := Nat.lt_of_le_of_lt h.2.1 h.2.2

/-- Different charged packets at one node give a forward triangle
in the original, possibly hidden, request graph. -/
theorem triangle {E : α → α → Prop} {x y u z : α} {i : Nat}
    (a : T.hit i x y) (b : T.hit i u z)
    (same : T.node i y = T.node i z)
    (sep : T.key (i+1) y < T.key (i+1) z)
    (rev : q.pos z < q.pos u)
    (last : ∀ w, E w y → q.pos y < q.pos w → p.pos w ≤ p.pos x) :
    p.pos x < p.pos u ∧ q.pos y < q.pos z ∧ ¬E u y := by
  have ab := T.separate i y z a.1 same sep
  have source := Nat.lt_of_lt_of_le (Nat.lt_trans a.2.2 ab) b.2.1
  have target : q.pos y < q.pos z := by
    have ne : q.pos y ≠ q.pos z := by
      intro eq
      rw [q.inj eq] at sep
      omega
    have backwards := T.localOrder i y z a.1 same
    have := T.down i z a.1
    omega
  exact ⟨source,target,fun e => Nat.not_lt_of_ge (last u e (Nat.lt_trans target rev)) source⟩

end Pass
end LinearMatroid.PacketCrossing
