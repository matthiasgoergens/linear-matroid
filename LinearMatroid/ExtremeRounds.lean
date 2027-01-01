import Std

/-! The parallel circuit batch. Colours identify blocks. The only matroid
input needed here is a hit in every queried union larger than the rank. -/
namespace LinearMatroid.ExtremeRounds

def masks : List Nat → List (List Nat)
  | [] => [[]]
  | c :: cs => masks cs ++ (masks cs).map (c :: ·)

theorem count (cs : List Nat) : (masks cs).length = 2 ^ cs.length := by
  induction cs with
  | nil => simp [masks]
  | cons c cs ih => simp [masks, ih, Nat.pow_succ, Nat.mul_two]

theorem includes (cs forbidden : List Nat) :
    ∃ m ∈ masks cs, ∀ c, c ∈ m ↔ c ∈ cs ∧ c ∉ forbidden := by
  induction cs with
  | nil => exact ⟨[], by simp [masks], by simp⟩
  | cons c cs ih =>
    obtain ⟨m, hm, he⟩ := ih
    by_cases h : c ∈ forbidden
    · exact ⟨m, List.mem_append_left _ hm, by grind⟩
    · exact ⟨c :: m, List.mem_append_right _ (List.mem_map.mpr ⟨m, hm, rfl⟩), by grind⟩

variable {α : Type} (colour : α → Nat)

def avoid (xs : List α) (bad : List Nat) :=
  xs.filter (fun x => decide (colour x ∉ bad))

theorem eraseCost (xs : List α) (bad : List Nat) (s : Nat)
    (bound : ∀ c, (xs.filter (fun x => colour x == c)).length ≤ s) :
    xs.length ≤ (avoid colour xs bad).length + bad.length * s := by
  induction bad with
  | nil => clear bound; induction xs <;> simp_all [avoid]
  | cons c cs ih =>
    have one (ys : List α) :
        (avoid colour ys cs).length ≤ (avoid colour ys (c :: cs)).length +
          (ys.filter (fun x => colour x == c)).length := by
      induction ys with
      | nil => simp [avoid]
      | cons y ys hy =>
        unfold avoid at *
        by_cases e : colour y = c
        · subst c; by_cases f : colour y ∈ cs <;> simp [f] at hy ⊢ <;> omega
        · by_cases f : colour y ∈ cs <;> simp [e, f, beq_iff_eq] at hy ⊢ <;> omega
    have := one xs
    have := bound c
    rw [List.length_cons, Nat.succ_mul]
    omega

theorem progress (xs hits : List α) (cs : List Nat) (s r : Nat)
    (cover : ∀ x ∈ xs, colour x ∈ cs)
    (bound : ∀ c, (xs.filter (fun x => colour x == c)).length ≤ s)
    (reply : ∀ m ∈ masks cs, r < (xs.filter (fun x => decide (colour x ∈ m))).length →
      ∃ x ∈ hits, colour x ∈ m) :
    xs.length ≤ r + hits.length * s := by
  obtain ⟨m, hm, he⟩ := includes cs (hits.map colour)
  have eq : avoid colour xs (hits.map colour) =
      xs.filter (fun x => decide (colour x ∈ m)) := by
    apply List.filter_congr
    intro x hx
    simp [he, cover x hx]
  have h := eraseCost colour xs (hits.map colour) s bound
  rw [List.length_map, eq] at h
  apply Classical.byContradiction
  intro fail
  obtain ⟨x, hx, hx'⟩ := reply m hm (by omega)
  exact ((he _).mp hx').2 (List.mem_map.mpr ⟨x, hx, rfl⟩)

end LinearMatroid.ExtremeRounds
