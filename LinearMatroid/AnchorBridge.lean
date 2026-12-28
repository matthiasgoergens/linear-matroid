import LinearMatroid.UnorderedAnchors

/-! A common set of columns per witness replaces individual prefix tests. -/
namespace LinearMatroid.AnchorBridge
open LinkPeel RowStars HiddenFrame
variable {α : Type} {M : Rank α} {A D B J L P K : Mask α} {i x : α}

theorem spanTransfer (xs : List α) (full : ∀ y, y ∈ xs)
    (cover : ∀ y, A y → Sp M D y) (h : Sp M A i) : Sp M D i := by
  classical
  have drop (ys : List α) (u : Sp M (fun y => D y ∨ (A y ∧ y ∈ ys)) i) :
      Sp M D i := by
    induction ys with
    | nil => simpa using u
    | cons y ys ih =>
      apply ih
      by_cases a : A y
      · apply substSpan (b := y) _ (up (cover y a) (fun _ d => Or.inl d))
        rwa [show (fun z => D z ∨ (A z ∧ z ∈ y::ys)) =
            add y (fun z => D z ∨ (A z ∧ z ∈ ys)) by
              funext z; simp [add]; grind] at u
      · rwa [show (fun z => D z ∨ (A z ∧ z ∈ y::ys)) =
            (fun z => D z ∨ (A z ∧ z ∈ ys)) by
              funext z; simp; grind] at u
  exact drop xs (up h (fun y a => .inr ⟨a,full y⟩))

/-- Known columns P give a necessary test for a minimal release, and
passing this test forces the link at a possibly different cut K. -/
theorem bridge (xs : List α) (full : ∀ y, y ∈ xs)
    (cover : ∀ y, K y → Sp M (before B J P) y) :
    (Sub P L → B i → wins M B J L x → ¬ wins M B (eraseRow J i) L x →
      linked M B P J i) ∧ (linked M B P J i → linked M B K J i) := by
  refine ⟨fun e b w n => essential e b w n, fun test bad => test ?_⟩
  apply spanTransfer xs full _ bad
  intro y h
  rcases h with a | k
  · have m : before B J P y := Or.inl a
    unfold Sp
    rw [show add y (before B J P) = before B J P by
      funext z; simp [add]; grind]
    exact Nat.le_refl _
  · exact cover y k

/-- All sampled labels up to the first nominee are spanned when
the cheapest rank-raising label is no cheaper than the chosen pivot.
Here C excludes the nominees and the first date is a strict cut. -/
theorem stop {C : Mask α} (date : α → Nat) (first pivot : Nat)
    (within : first ≤ pivot)
    (done : ∀ y, C y → ¬ Sp M D y → pivot ≤ date y) :
    ∀ y, C y ∧ date y < first → Sp M D y := by
  intro y h
  apply Classical.byContradiction
  intro bad
  have := done y h.1 bad
  exact Nat.not_lt_of_ge (Nat.le_trans within this) h.2

/-- Each successful minimum probe consumes one unit of residual rank. -/
theorem budget (ys : List α) (cap : Nat)
    (lim : ∀ X, M.r X ≤ cap)
    (raises : ∀ pre y post, ys = pre ++ y :: post →
      ¬ Sp M (fun a => D a ∨ a ∈ pre) y) :
    M.r D + ys.length ≤ cap := by
  induction ys generalizing D with
  | nil => simpa using lim D
  | cons y ys ih =>
    have h : M.r D < M.r (add y D) := by
      apply Nat.lt_of_not_ge
      simpa [Sp] using raises [] y ys rfl
    have tail := ih (D := add y D) (by
      intro pre a post e
      have u := raises (y::pre) a post (by simp [e])
      rwa [show (fun b => D b ∨ b ∈ y::pre) =
           (fun b => add y D b ∨ b ∈ pre) by funext b; simp [add]; grind] at u)
    simp only [List.length_cons]
    omega

end LinearMatroid.AnchorBridge
