import LinearMatroid.RecordScan
import LinearMatroid.PairCert

/-! A failed coverage test elects an outsider of the current prefix.
Rebuilding on that prefix with the outsider contracted consumes one
unit of the local winner budget, independently of the row support. -/
namespace LinearMatroid.PrefixRebuild
open LocalTimes PairCert
variable {α : Type} (M : Rank α) (lt : α → α → Prop)

def floorSet (C T H : Mask α) (y : α) : Mask α :=
  fun z => C z ∨ H z ∨ (T z ∧ lt z y)

def covers (C T H V : Mask α) :=
  ∀ y, V y → spans M (floorSet lt C T H y) y

def winners (C T V : Mask α) : Mask α :=
  fun x => V x ∧ ¬ spans M (floorSet lt C T (fun z => V z ∧ lt z x) x) x

variable {M lt} {C T H V : Mask α} {y : α}

theorem hit (E : Ground α) (trans : ∀ a b c, lt a b → lt b c → lt a c)
    (irr : ¬ lt y y) (old : covers M lt C T H V)
    (fail : ¬ spans M (floorSet lt C T H y) y) :
    winners M lt C T (add y V) y := by
  refine ⟨Or.inl rfl, fun h => fail ?_⟩
  apply through E.xs E.full h
  intro z hz
  by_cases p : floorSet lt C T H y z
  · exact TreeSpans.flat E.xs E.full (fun _ a => a) p rfl
  rcases hz with e|⟨e,hz⟩|e
  · exact (p (.inl e)).elim
  · rcases e with rfl|e
    · contradiction
    intro gain
    apply old z e
    apply Rank.smaller _ gain
    exact fun u hu => hu.imp id (Or.imp id (fun a => ⟨a.1,trans u z y a.2 hz⟩))
  exact (p (.inr (.inr e))).elim

theorem descent (E : Ground α) (freshY : ¬ V y)
    (win : winners M lt C T (add y V) y) :
    card E (winners M lt (add y C) T V) + 1 ≤
      card E (winners M lt C T (add y V)) := by
  have notMem : ¬ winners M lt (add y C) T V y := fun h => freshY h.1
  rw [← fresh E notMem]
  apply CircuitQuota.mono _ E.xs
  intro z hz
  rcases hz with rfl|⟨e,h⟩
  · exact win
  refine ⟨Or.inr e, fun bad => h ?_⟩
  intro pos
  apply bad
  apply Rank.smaller _ pos
  simp only [Sub, floorSet, add]
  grind

theorem rebuild (E : Ground α) (child : covers M lt (add y C) T H V) :
    covers M lt C T (add y H) (add y V) := by
  intro z hz
  rcases hz with rfl|mem
  · exact TreeSpans.flat E.xs E.full (fun _ a => a)
      (show floorSet lt C T (add z H) z z from .inr (.inl (.inl rfl))) rfl
  intro pos
  apply child z mem
  apply Rank.smaller _ pos
  simp only [Sub, floorSet, add]
  grind

/-- A local loss budget can only fall when more rows are contracted.
This also applies to an entire private group in a sampled release. -/
theorem project {C' T' : Mask α} (sub : Sub C C')
    (rows : ∀ z, T z → C' z ∨ T' z) :
    Sub (winners M lt C' T' V) (winners M lt C T V) := by
  intro x hx
  refine ⟨hx.1, fun bad => hx.2 ?_⟩
  intro pos
  apply bad
  apply Rank.smaller _ pos
  rintro z (c|v|⟨t,h⟩)
  · exact .inl (sub z c)
  · exact .inr (.inl v)
  exact (rows z t).elim Or.inl (fun u => .inr (.inr ⟨u,h⟩))

/-- In the reverse exposure, one more arrival can at most double
the exponential moment on the exceptional branch. -/
theorem moment (q no yes cap : Rat)
    (lo : 0 ≤ q) (hi : q ≤ 1) (l : no ≤ cap) (r : yes ≤ cap) :
    (1-q)*no + q*(2*yes) ≤ (1+q)*cap := by
  have := Rat.mul_nonneg (show 0 ≤ 1-q by grind) (show 0 ≤ cap-no by grind)
  have := Rat.mul_nonneg lo (show 0 ≤ cap-yes by grind)
  grind

theorem overflow (n limit : Nat) : (n-limit)*2^limit ≤ 2^n := by
  by_cases h : n ≤ limit
  · simp [Nat.sub_eq_zero_of_le h]
  have g (k : Nat) : k ≤ 2^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      have := Nat.pow_pos (n := k) (by decide : 0 < 2)
      rw [Nat.pow_succ]; omega
  have := Nat.mul_le_mul_right (2^limit) (g (n-limit))
  rwa [← Nat.pow_add, Nat.sub_add_cancel (by omega : limit ≤ n)] at this

end LinearMatroid.PrefixRebuild
