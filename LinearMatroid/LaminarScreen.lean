import LinearMatroid.Freeze

/-! Upper bounds on true winners in a set of rejected labels whose
prerequisites are nested. The actual weight list is expensive first. -/
namespace LinearMatroid.LaminarScreen
open Classical LocalOrder Freeze
noncomputable section
variable {α : Type}

theorem rankMono (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    {U V : Mask α} (sub : Sub U V) : M.r U ≤ M.r V := by
  have t := total M U V xs
  rw [show pool U V xs = V by funext x; simp [pool,seen,full]; grind [Sub]] at t
  omega

/-- Y comprises true winners from the target groups so far. At this
stage every label of the new group J comes after C in weight order.
All of Y that still wins over C contributes rank. -/
theorem increment (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (C Y J : Mask α) (sub : Sub J Y)
    (wins : ∀ x t, (∃ a, xs = a ++ x::t) → Y x → takeItem M allItems x t)
    (early : ∀ x t, (∃ a, xs = a ++ x::t) → J x → ∀ y, C y → y ∈ t) :
    M.r (join C (fun y => Y y ∧ ¬J y)) + sizeOfMask J xs ≤ M.r (join C Y) := by
  let D : Mask α := fun y => Y y ∧ ¬J y
  have cmp (ys : List α) (tail : ∃ a, xs = a ++ ys) :
      tally (pick M C D) ys + sizeOfMask J ys ≤ tally (pick M C Y) ys := by
    induction ys with
    | nil => simp [sizeOfMask,tally]
    | cons x t ih =>
      obtain ⟨a,e⟩ := tail
      specialize ih ⟨a ++ [x], by simp [e]⟩
      have imp (h : pick M C D x t ∨ J x) : pick M C Y x t := by
        have y : Y x := h.elim (fun p => p.1.1) (sub x)
        have w := (wins x t ⟨a,e⟩ y).2
        refine ⟨y, ?_⟩
        by_cases c : ∀ z, C z → z ∈ t
        · exact Rank.smaller (fun z p => ⟨p.elim (c z) And.left,trivial⟩) w
        obtain ⟨z,hz,nz⟩ := by simpa using c
        have no (u : List α) (p : ∃ b, xs = b ++ x::u) (n : z ∉ u) : ¬J x :=
          fun j => n (early x u p j z hz)
        have k := h.resolve_right (no t ⟨a,e⟩ nz)
        refine Rank.smaller ?_ k.2
        rintro y' (g|⟨mem,hy⟩)
        · exact .inl g
        obtain ⟨b,d,eq⟩ := List.append_of_mem mem
        refine .inr ⟨mem,hy,?_⟩
        intro j
        have u := early y' d ⟨a ++ x::b, by simp [e,eq]⟩ j z hz
        exact nz (by simp [eq,u])
      have excl : pick M C D x t → ¬J x := fun p => p.1.2
      simp only [tally,sizeOfMask] at ih ⊢
      grind
  have a := total M C D xs
  have b := total M C Y xs
  have eq (V : Mask α) : pool C V xs = join C V := by funext y; simp [pool,join,seen,full]
  rw [eq] at a b
  have := cmp xs ⟨[],rfl⟩
  change M.r (join C D) + _ ≤ _
  omega

/-- Each stage first expands the prerequisites C to D and then adds
targets to V, of which J are new true winners. w counts those winners,
b counts the rank jumps of the schedule. -/
inductive Steps (M : Rank α) (xs : List α) :
    Mask α → Mask α → Mask α → Nat → Nat → Prop
  | start (C : Mask α) : Steps M xs C (fun _ => False) (fun _ => False) 0 0
  | step {C D Y V U J : Mask α} {w b : Nat}
      (prev : Steps M xs C (fun x => Y x ∧ ¬ J x) V w b)
      (grow : Sub C D) (inside : Sub J Y) (targets : Sub Y U) (more : Sub V U)
      (wins : ∀ x t, (∃ a, xs = a ++ x::t) → Y x → takeItem M allItems x t)
      (early : ∀ x t, (∃ a, xs = a ++ x::t) → J x → ∀ y, D y → y ∈ t) :
      Steps M xs D Y U (w + sizeOfMask J xs)
        (b + (M.r (join D U) - M.r (join D V)))

theorem bound {M : Rank α} {xs : List α} (full : ∀ x, x ∈ xs)
    {C Y V : Mask α} {w b : Nat} (s : Steps M xs C Y V w b) :
    Sub Y V ∧ w + M.r (join C V) ≤ b + M.r (join C Y) := by
  induction s with
  | start => exact ⟨fun _ h => h, Nat.le_refl _⟩
  | @step C D Y V U J w b prev grow inside targets more wins early ih =>
    refine ⟨targets, ?_⟩
    have gain := increment M xs full D Y J inside wins early
    have dr' := dr M xs full (A := join C (fun x => Y x ∧ ¬J x)) (B := join C V)
      (fun x h => h.imp_right (ih.1 x)) D
    have eq (X : Mask α) : join (join C X) D = join D X := by
      funext x; simp [join]; grind [Sub]
    rw [eq,eq] at dr'
    omega

theorem screen {M : Rank α} {xs : List α} (full : ∀ x, x ∈ xs)
    {C Y V : Mask α} {w b : Nat} (s : Steps M xs C Y V w b) : w ≤ b := by
  have h := bound full s
  have := rankMono M xs full (U := join C Y) (V := join C V)
    (fun x p => p.imp_right (h.1 x))
  omega

/-- Prefix repair from an independent subset of a dominating guess. -/
theorem deficit (rank guess basis missing : Nat) (dominates : rank ≤ guess)
    (retain : guess ≤ basis + missing) : rank - basis ≤ missing := by omega

end
end LinearMatroid.LaminarScreen
