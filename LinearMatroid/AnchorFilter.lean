import LinearMatroid.SharedAnchor

/-! Releasing rows while thinning challengers. -/
namespace LinearMatroid.AnchorFilter
open Classical LocalOrder ReleaseTail SquareRepair
noncomputable section
variable {α : Type}

def query (M : Rank α) (B U : Mask α) (S : Mask α) :=
  corner M B (fun x => B x ∧ ¬ U x) S

/-- An earlier winner that is still offered survives both changes. -/
theorem promote (M : Rank α) (B U V S T : Mask α)
    (larger : Sub U V) (thinner : Sub T S) (x : α) (t : List α)
    (kept : B x ∨ T x) (disjoint : ∀ y, S y → ¬ B y)
    (win : query M B U S x t) : query M B V T x t := by
  refine ⟨?_,Rank.smaller ?_ win.2⟩
  · rcases kept with b|off
    · rcases win.1 with h|h
      · exact .inl ⟨b,fun bad => h.2 ⟨b,fun u => bad.2 (larger x u)⟩⟩
      · exact False.elim (disjoint x h b)
    · exact .inr off
  intro y h
  rcases h with c|⟨seen,r|s⟩
  · exact .inl ⟨c.1,fun u => c.2 (larger y u)⟩
  · by_cases u : U y
    · exact .inr ⟨seen,.inl ⟨r.1,fun z => z.2 u⟩⟩
    · exact .inl ⟨r.1,u⟩
  · exact .inr ⟨seen,.inr (thinner y s)⟩

def light (M : Rank α) (B U : Mask α) (x : α) (t : List α)
    (S : Mask α) : Rat :=
  if query M B U (add x S) x t then 1 else 0

/-- The expected number of sampled external wins pays for testing
individual restoration. Each pair (request,x) uses this same coin. -/
theorem price (M : Rank α) (B U : Mask α) (x : α) (t xs : List α)
    (nd : xs.Nodup) (mem : x ∈ xs) (p : Rat) :
    let empty : Mask α := fun _ => False
    let f := light M B U x t
    mean p (BlockSponsor.gated x f) xs empty = p * mean p f xs empty := by
  intro empty f
  apply BlockSponsor.coin p x f _ xs nd mem empty (by simp [empty])
  intro S
  have eq : add x (add x S) = add x S := by funext y; simp [add]
  unfold f light
  rw [eq]

/-- Restricting each request to sampled challengers loses no chance
to report a genuine external winner. -/
theorem cover (M : Rank α) (B U X S : Mask α) (thin : Sub S X)
    (disjoint : ∀ y, X y → ¬ B y) (x : α) (t : List α)
    (out : X x) (win : query M B U X x t) : light M B U x t S = 1 := by
  have sub : Sub (add x S) X := by
    intro y h
    rcases h with rfl | s
    · exact out
    · exact thin y s
  exact ite_eq_left (promote M B U U X _ (fun _ h => h) sub x t (.inr (.inl rfl)) disjoint win)

end
end LinearMatroid.AnchorFilter
