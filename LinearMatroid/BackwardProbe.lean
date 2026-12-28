import LinearMatroid.MovingCut

/-! Charge a propagated obstruction to the preceding probe or a
new generator entering the group of the probed key. -/
namespace LinearMatroid.BackwardProbe

variable {α : Type}

/-- Old comparisons and new comparison generators since one probe. -/
inductive Walk (P N : α → α → Prop) (s : α) : α → Prop
  | start : Walk P N s s
  | step {u v} : Walk P N s u → (P u v ∨ N u v) → Walk P N s v

/-- Looking backwards along the walk, the last new edge has an
old suffix. If none is new the initial label has an old suffix. -/
theorem suffix {P N : α → α → Prop} {s x : α}
    (trans : ∀ i j k, P i j → P j k → P i k) (path : Walk P N s x) :
    ∃ v, Walk P N s v ∧ (v = s ∨ ∃ u, N u v) ∧ (v = x ∨ P v x) := by
  induction path with
  | start => exact ⟨s,.start,.inl rfl,.inl rfl⟩
  | @step u w prev edge ih =>
    rcases edge with old | fresh
    · obtain ⟨v,a,b,h⟩ := ih
      refine ⟨v,a,b,.inr ?_⟩
      rcases h with rfl | p
      · exact old
      exact trans v u w p old
    exact ⟨w,.step prev (.inr fresh),.inr ⟨u,fresh⟩,.inl rfl⟩

/-- An old outside predecessor in the earlier bracket gives a
prediction. The other case names a new edge and a near pair. -/
theorem backward {P N : α → α → Prop} {s x : α}
    (t : α → Nat) (near : α → α → Prop) (lo hi : Nat)
    (trans : ∀ i j k, P i j → P j k → P i k)
    (old : ∀ i j, P i j → t i < t j)
    (fresh : ∀ i j, N i j → t i < t j)
    (self : near x x) (path : Walk P N s x) (outside : ¬ near s x)
    (lower : lo < t s) (upper : t x < hi) :
    (∃ v, P v x ∧ ¬ near v x ∧ lo < t v ∧ t v < hi) ∨
    (∃ u v, N u v ∧ near v x ∧ (v = x ∨ P v x)) := by
  obtain ⟨v,w,c,last⟩ := suffix trans path
  by_cases same : near v x
  · rcases c with rfl | ⟨u,e⟩
    · exact False.elim (outside same)
    exact .inr ⟨u,v,e,same,last⟩
  have bound : ∀ z, Walk P N s z → lo < t z := by
    intro z wz
    induction wz with
    | start => exact lower
    | @step i j _ e ih =>
      exact Nat.lt_trans ih (e.elim (old i j) (fresh i j))
  rcases last with rfl | p
  · exact False.elim (same self)
  exact .inl ⟨v,p,same,bound v w,Nat.lt_trans (old v x p) upper⟩

/-- A crossing dependency y → s carried to x via s P x either
witnesses a direct outgoing obstruction or starts the backward test. -/
theorem split (y s x loX hiY : Nat)
    (dep : y < s) (edge : s < x) (overlap : loX < hiY) :
    (y < s ∧ s < hiY) ∨ (loX < s ∧ s < x) := by omega

/-- The time windows attached to successive probes of a fixed key
do not double charge a comparison. -/
theorem disjoint (a b c d r : Nat) (first : a < r ∧ r ≤ b)
    (order : b ≤ c) (second : c < r ∧ r ≤ d) : False := by omega

/-- A stale lower snapshot can only obstruct via a newly acquired
public predecessor above the current raw lower endpoint. -/
theorem stale {P Q E : α → α → Prop} (t : α → Nat)
    (grow : ∀ i j, P i j → Q i j)
    (dt : ∀ i j, E i j → t i < t j)
    (i x : α) (a u : Nat)
    (arc : PosetCut.residual Q E i x)
    (absent : ¬ PosetCut.residual P E i x)
    (cause : a < t i ∨ (a < u ∧ ∀ k, E i k → Q k x → u ≤ t k)) :
    ∃ k, Q k x ∧ ¬ P k x ∧ a < t k := by
  obtain ⟨k,e,q,p⟩ := MovingCut.incoming P Q E grow i x arc absent
  refine ⟨k,q,p,?_⟩
  rcases cause with lt | ⟨lt,h⟩
  · exact Nat.lt_trans lt (dt i k e)
  exact Nat.lt_of_lt_of_le lt (h k e q)

/-- A reset based on a near predecessor cannot use it again once
the replacement snapshot has been taken. -/
theorem once {P Q : α → α → Prop} (grow : ∀ i j, P i j → Q i j)
    (s x : α) (old : P s x) (new : ¬ Q s x) : False := new (grow s x old)

/-- The charge coefficient c is h(2h+1). A includes exceptional
rounds and the scaled one-time costs. B includes the shared records
except the three flags per probe. -/
theorem budget (F V Z A B c : Nat) (both : V ≤ 2*F)
    (charge : F ≤ A + c*Z) (info : 16*c*Z ≤ B + 4*V) :
    V ≤ 4*A + B := by
  rw [Nat.mul_assoc 16 c Z] at info
  omega

end LinearMatroid.BackwardProbe
