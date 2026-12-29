import LinearMatroid.ShoreAnchors

/-! Following an unresolved outside label backwards through projected rounds. -/
namespace LinearMatroid.ShoreRounds
open SwapComponents
variable {α : Type} {P : α → α → Prop} {S : Mask α} {x : α}

/-- At a surviving trace, adding deadlines enlarges the greatest minimiser.
The intersection is feasible for the old problem and the union for the new. -/
theorem grows (s : Mask α → Int) (A B : Mask α)
    (submod : s (cap A B) + s (cup A B) ≤ s A + s B)
    (old : s A ≤ s (cap A B))
    (greatest : s (cup A B) ≤ s B → Sub (cup A B) B) : Sub A B := by
  have h := greatest (by omega)
  exact fun _ a => h _ (Or.inl a)

/-- The first missing label below a missing target is available. -/
theorem first (irr : ∀ z, ¬ P z z) (tr : ∀ a b c, P a b → P b c → P a c)
    (xs : List α) (ord : xs.Pairwise (fun a b => ¬ P b a)) (absent : ¬ S x)
    (allBelow : ∀ z, z = x ∨ P z x → ¬ S z → z ∈ xs) :
    ∃ y, (y = x ∨ P y x) ∧ avail P S y := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil (allBelow x (Or.inl rfl) absent))
  | cons y ys ih =>
    obtain ⟨h,t⟩ := List.pairwise_cons.mp ord
    by_cases e : (y = x ∨ P y x) ∧ ¬ S y
    · refine ⟨y,e.1,e.2,fun z q => Classical.byContradiction fun n => ?_⟩
      have zx : P z x := e.1.elim (fun a => a ▸ q) (tr _ _ _ q)
      rcases List.mem_cons.mp (allBelow z (Or.inr zx) n) with d|m
      · exact irr y (d ▸ q)
      · exact h _ m q
    · apply ih t
      intro z b n
      exact (List.mem_cons.mp (allBelow z b n)).resolve_left (fun d => e (d ▸ And.intro b n))

/-- Fix a cover trace I surviving all rounds. E is the biggest lift of I.
Every available omission is live at I. The next round inserts every
label in E with the same prerequisite set as such an omission. -/
theorem chain (irr : ∀ z, ¬ P z z) (tr : ∀ a b c, P a b → P b c → P a c)
    (xs : List α) (ord : xs.Pairwise (fun a b => ¬ P b a)) (full : ∀ y, y ∈ xs)
    (E : Mask α) (idealE : ideal P E) (U : α → Mask α)
    (mono : ∀ a b, P a b → Sub (U a) (U b))
    (T : Nat → Mask α) (live : Mask α) (n : Nat)
    (up : ∀ i, i < n → Sub (T i) (T (i+1)))
    (alive : ∀ i, i < n → ∀ y, E y → avail P (T i) y → live y)
    (fire : ∀ i, i < n → ∀ y, E y → avail P (T i) y →
      ∀ z, E z → U y = U z → T (i+1) z)
    (ex : E x) (missing : ¬ T n x) :
    ∃ ys : List α, ys.length = n ∧
      (∀ y ∈ ys, live y ∧ P y x ∧ U y ≠ U x) ∧
      ys.Pairwise (fun a b => P a b ∧ U a ≠ U b) := by
  induction n generalizing x with
  | zero => exact ⟨[],by simp⟩
  | succ n ih =>
    have absent : ¬ T n x := fun h => missing (up n (by omega) x h)
    obtain ⟨y,below,a⟩ := first irr tr xs ord absent (fun z _ _ => full z)
    have ey : E y := below.elim (fun d => d.symm ▸ ex) (fun p => idealE _ _ p ex)
    have diff : U y ≠ U x := fun d => missing (fire n (by omega) y ey a x ex d)
    have yx := below.resolve_left (fun d => diff (congrArg U d))
    obtain ⟨ys,len,ok,pairs⟩ := ih (fun i h => up i (by omega))
      (fun i h => alive i (by omega)) (fun i h => fire i (by omega)) ey a.1
    refine ⟨ys ++ [y],by simp [len],?_,?_⟩
    · intro z hz
      rcases List.mem_append.mp hz with m|m
      · obtain ⟨l,p,_⟩ := ok z m
        refine ⟨l,tr _ _ _ p yx,fun d => diff (funext fun t => propext ⟨mono _ _ yx t,?_⟩)⟩
        rw [← d]
        exact mono _ _ p t
      · have : z = y := by simpa using m
        subst z
        exact ⟨alive n (by omega) y ey a,yx,diff⟩
    · rw [List.pairwise_append]
      exact ⟨pairs,by simp,fun z m b hb => by
        have : b = y := by simpa using hb
        subst b
        exact (ok z m).2⟩

end LinearMatroid.ShoreRounds
