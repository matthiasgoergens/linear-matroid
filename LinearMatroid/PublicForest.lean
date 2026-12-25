import LinearMatroid.MaskSpan

namespace LinearMatroid.MaskSpan
open ContactForest ForestCount

private theorem minimum {α : Type} (P : α → Prop) (cost : α → Nat) (x : α) (hx : P x) :
    ∃ y, P y ∧ ∀ z, P z → cost y ≤ cost z := by
  by_cases smaller : ∃ z, P z ∧ cost z < cost x
  · obtain ⟨z, hz, lt⟩ := smaller
    exact minimum P cost z hz
  exact ⟨x, hx, fun z hz => Nat.le_of_not_lt fun lt => smaller ⟨z, hz, lt⟩⟩
termination_by cost x

private theorem existsBest {α : Type} (G : List (α × α)) (p : α → Int)
    (pos : ∀ e ∈ G, 0 < gap p e) : ∃ F, best G F p := by
  have self : spans G G := ⟨fun _ h => h, fun _ h => h⟩
  obtain ⟨F, s, le⟩ := minimum (spans G) (fun L => (weight p L).toNat) G self
  refine ⟨F, s, fun C sc => ?_⟩
  have nonneg : ∀ L, L ⊆ G → 0 ≤ weight p L := by
    intro L
    induction L with
    | nil => simp [weight]
    | cons a L ih =>
      intro sub
      obtain ⟨ha, hl⟩ := List.cons_subset.mp sub
      have := ih hl
      have := pos a ha
      simp only [weight, gap, List.map_cons, List.sum_cons] at *
      omega
  have := nonneg C sc.1
  have h : (weight p F).toNat ≤ (weight p C).toNat := le C sc
  omega

variable {n : Nat}

/-- Public enumeration for tie-breaking only. No weight queries. -/
private def lists (n : Nat) : Nat → List (Edges n)
  | 0 => [[]]
  | d+1 => [] :: (List.finRange n).flatMap fun a =>
      (List.finRange n).flatMap fun b => (lists n d).map ((a,b) :: ·)

private theorem enumerated (F : Edges n) (d : Nat) (h : F.length ≤ d) :
    F ∈ lists n d := by
  induction d generalizing F with
  | zero => simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h), lists]
  | succ d ih =>
    cases F with
    | nil => simp [lists]
    | cons e F =>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e.1, List.mem_finRange _,
        List.mem_flatMap.mpr ⟨e.2, List.mem_finRange _, List.mem_map.mpr
          ⟨F, ih F (by simpa using h), rfl⟩⟩⟩)

def tie (F : Edges n) := (lists n n).idxOf F

private theorem lookup (F : Edges n) (h : F.length ≤ n) :
    (lists n n)[tie F]? = some F := by
  have lt := List.idxOf_lt_length_iff.mpr (enumerated F n h)
  unfold tie
  rw [List.getElem?_eq_getElem lt, List.getElem_idxOf lt]

/-- The forest is selected separately for every input. Its public
feasibility test and tie order use only the graph and label set. -/
theorem record (graph : (Fin n → Bool) → Edges n) (b : Fin n → Bool) (p : Fin n → Int)
    (orient : ∀ e ∈ graph b, b e.1 = true ∧ b e.2 = false)
    (pos : ∀ e ∈ graph b, 0 < gap p e) :
    ∃ r : Record n 0 (fun a => spans (graph a)) tie,
      r.basis = b ∧ r.potential = p ∧ best (graph b) r.forest p := by
  obtain ⟨A, ha⟩ := existsBest (graph b) p pos
  obtain ⟨F, hf, least⟩ := minimum (fun L => best (graph b) L p) tie A ha
  have bound : ∀ L, best (graph b) L p → L.length ≤ n := by
    intro L h
    simpa using short h pos (List.finRange n) List.mem_finRange
  refine ⟨⟨b, F, bound F hf, hf.1, ?_, ?_, p, ?_, [], rfl⟩, rfl, rfl, hf⟩
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact (orient e (hf.1.1 he)).1
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact (orient e (hf.1.1 he)).2
  intro C sc eq ne
  have hc : best (graph b) C p := ⟨sc, fun L sl => eq ▸ hf.2 L sl⟩
  apply Nat.lt_of_le_of_ne (least C hc)
  intro same
  have l := lookup F (bound F hf)
  rw [same, lookup C (bound C hc)] at l
  exact ne (Option.some.inj l)

end LinearMatroid.MaskSpan
