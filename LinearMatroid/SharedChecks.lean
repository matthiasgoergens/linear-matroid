import Std

namespace LinearMatroid.SharedChecks

/-- Hidden slots count the sorted probes cheaper than each label.
A threshold b asks whether the label precedes probe b (zero based),
including equality with that probe, which is publicly known. -/
inductive Tree {α : Type} (m : Nat) (goal : ((α → Nat) → Prop) → Prop) :
    ((α → Nat) → Prop) → Nat → Prop where
  | stop {p n} : goal p → Tree m goal p n
  | ask {p n} (x : α) (b : Nat) : b < m →
      Tree m goal (fun s => p s ∧ s x ≤ b) n →
      Tree m goal (fun s => p s ∧ b < s x) n →
      Tree m goal p (n+1)

variable {α : Type} {m : Nat} {g : ((α → Nat) → Prop) → Prop}

theorem locate (x : α) (h t lo hi : Nat) (p : (α → Nat) → Prop)
    (endpt : hi ≤ m) (width : hi < lo + 2^h)
    (inv : ∀ s, p s → lo ≤ s x ∧ s x ≤ hi)
    (finish : ∀ q, (∀ s, q s → p s) →
      (∀ s u, q s → q u → s x = u x) → Tree m g q t) :
    Tree m g p (t+h) := by
  induction h generalizing lo hi p with
  | zero =>
    apply finish p (fun _ a => a)
    intro s u a b
    have := inv s a
    have := inv u b
    simp at width
    omega
  | succ h ih =>
    rw [Nat.pow_succ] at width
    by_cases narrow : hi < lo + 2^h
    · have pad {j : Nat} {q : (α → Nat) → Prop} (tree : Tree m g q j) :
          Tree m g q (j+1) := by
        induction tree with
        | stop ok => exact .stop ok
        | ask y b ok _ _ l r => exact .ask y b ok l r
      exact pad (ih lo hi p endpt narrow inv finish)
    · have pow : 0 < 2^h := Nat.two_pow_pos h
      apply Tree.ask x (lo + 2^h - 1) (by omega)
      · apply ih lo (lo + 2^h - 1) _ (by omega) (by omega)
        · exact fun s a => ⟨(inv s a.1).1,a.2⟩
        · exact fun q sub => finish q (fun s a => (sub s a).1)
      · apply ih (lo + 2^h) hi _ endpt (by omega)
        · intro s a
          have := inv s a.1
          omega
        · exact fun q sub => finish q (fun s a => (sub s a).1)

theorem batch (xs : List α) (h : Nat) (width : m < 2^h)
    (p : (α → Nat) → Prop) (inv : ∀ s, p s → ∀ x, s x ≤ m)
    (finish : ∀ q, (∀ s, q s → p s) →
      (∀ s u, q s → q u → ∀ x ∈ xs, s x = u x) → g q) :
    Tree m g p (xs.length*h) := by
  induction xs generalizing p with
  | nil => exact .stop (finish p (fun _ a => a) (by simp))
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul]
    apply locate x h _ 0 m p (Nat.le_refl _) (by simpa)
      (fun s a => ⟨Nat.zero_le _,inv s a x⟩)
    intro q sub agree
    apply ih q (fun s a => inv s (sub s a))
    intro r sub' rest
    apply finish r (fun s a => sub s (sub' s a))
    intro s u a b y hy
    rcases List.mem_cons.mp hy with rfl | mem
    · exact agree s u (sub' s a) (sub' u b)
    · exact rest s u a b y mem

/-- Uniform additive error for empirical scores suffices even if the
selected index depends on all sampled replies. -/
theorem score {ι : Type} (truth obs : ι → Rat) (ε : Rat)
    (lower : ∀ i, truth i ≤ obs i + ε) (upper : ∀ i, obs i ≤ truth i + ε)
    (i j : ι) (best : obs i ≤ obs j) : truth i ≤ truth j + 2*ε := by
  have := lower i
  have := upper j
  grind

end LinearMatroid.SharedChecks
