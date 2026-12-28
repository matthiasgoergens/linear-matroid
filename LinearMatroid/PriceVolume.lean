import LinearMatroid.PrunedForecast

/-! A reverse decoder can process a whole depth with one mask.
A phase records the terminal depths removed, in removal order. -/
namespace LinearMatroid.PriceVolume
open PrunedForecast

def batch (d : Nat) (js : List Nat) := js.map (fun j => (d,j))

theorem shrink (k : Nat) (xs ys : List Step) :
    (ys.filter (live k)).length ≤ ((xs ++ ys).filter (live k)).length := by
  rw [List.filter_append,List.length_append]
  omega

theorem phase (cap : Nat → Nat) (d : Nat) (js : List Nat) (tail : List Step)
    (deeper : ∀ k, d < k →
      ((batch d js ++ tail).filter (live k)).length ≤ cap k)
    (rest : Schedule cap tail) : Schedule cap (batch d js ++ tail) := by
  induction js with
  | nil => exact rest
  | cons j js ih =>
    simp only [batch,List.map_cons,List.cons_append] at *
    rw [Schedule]
    have sub (k : Nat) := shrink k [(d,j)] (js.map (fun j => (d,j)) ++ tail)
    refine ⟨fun k paid' => deeper k ?_, ih fun k h => Nat.le_trans (sub k) (deeper k h)⟩
    exact (of_decide_eq_true paid').1

/-- At entry to level d, every deeper population has been drained
to its own cap. This remains true at the end of the batch. -/
def Plan (cap : Nat → Nat) : Nat → List Step → Prop
  | 0, xs => (∀ k, 0 < k → (xs.filter (live k)).length ≤ cap k) ∧
      ∀ s ∈ xs, s.1 = 0
  | d+1, xs => ∃ js tail, xs = batch (d+1) js ++ tail ∧
      (tail.filter (live (d+1))).length ≤ cap (d+1) ∧ Plan cap d tail

theorem sound (cap : Nat → Nat) (D : Nat) (xs : List Step)
    (h : Plan cap D xs)
    (high : ∀ k, D < k → (xs.filter (live k)).length ≤ cap k) :
    Schedule cap xs := by
  induction D generalizing xs with
  | zero =>
    rw [Plan] at h
    have eq : batch 0 (xs.map Prod.snd) = xs := by
      simp only [batch,List.map_map]
      exact List.map_congr_left (f := (fun j => (0,j)) ∘ Prod.snd) (g := id) (fun s hs => Prod.ext (h.2 s hs).symm rfl)
        |>.trans (List.map_id _)
    have := phase cap 0 (xs.map Prod.snd) [] (by simpa [eq] using h.1) (by simp [Schedule])
    simpa [eq] using this
  | succ d ih =>
    rw [Plan] at h
    obtain ⟨js,tail,rfl,small,rest⟩ := h
    apply phase cap (d+1) js tail high
    apply ih tail rest
    intro k hk
    by_cases e : k = d+1
    · exact e.symm ▸ small
    exact Nat.le_trans (shrink k _ _) (high k (by omega))

theorem suffix (cap : Nat → Nat) (D : Nat) (xs : List Step)
    (h : Plan cap D xs) (depth : ∀ s ∈ xs, s.2 ≤ D) :
    bill xs D ≤ ((List.range D).map fun i => cap (i+1)).sum := by
  apply budget cap xs D (sound cap D xs h ?_)
  intro k hk
  have nil : xs.filter (live k) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro s hs
    have := depth s hs
    simp [live,show ¬ k ≤ s.2 by omega]
  simp [nil]

end LinearMatroid.PriceVolume
