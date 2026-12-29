import LinearMatroid.AnchorFilter
import LinearMatroid.FlexibleBlock

/-! Two independent block samples. Restore an absent challenger first
at the common base, then only in blocks where it is still needed. -/
namespace LinearMatroid.FreshBlocks
open Classical LocalOrder AnchorFilter ReleaseTail
noncomputable section
variable {α : Type}

def offer (H Q : Mask α) := fun z => H z ∨ Q z

/-- A block report excludes a successful individual restoration at
the common base. H contains the permanently retained outsiders. -/
def extra (M : Rank α) (B A V H : Mask α) (x : α) (t : List α)
    (Q : Mask α) : Rat :=
  if ¬ query M B A (offer H (add x Q)) x t ∧
      query M B V (offer H (add x Q)) x t then 1 else 0

theorem price (M : Rank α) (B A V H : Mask α) (x : α) (t xs : List α)
    (nd : xs.Nodup) (mem : x ∈ xs) (q : Rat) :
    let empty : Mask α := fun _ => False
    let f := extra M B A V H x t
    mean q (BlockSponsor.gated x f) xs empty = q * mean q f xs empty := by
  intro empty f
  apply BlockSponsor.coin q x f _ xs nd mem empty (by simp [empty])
  intro Q
  have eq : add x (add x Q) = add x Q := by funext y; simp [add]
  unfold f extra
  rw [eq]

theorem hit (M : Rank α) (B A V H Q : Mask α) (x : α) (t : List α)
    (mem : Q x) :
    extra M B A V H x t Q = 1 ↔
      ¬ query M B A (offer H Q) x t ∧ query M B V (offer H Q) x t := by
  have eq : add x Q = Q := by funext y; unfold add; grind
  simp [extra,eq]

theorem coverage (M : Rank α) (B X A U V H Q : Mask α) (x : α) (t : List α)
    (more : Sub U V) (thin : Sub (offer H Q) X)
    (disjoint : ∀ y, X y → ¬ B y) (out : X x)
    (win : query M B U X x t) :
    query M B A (offer H (add x Q)) x t ∨ extra M B A V H x t Q = 1 := by
  have sub : Sub (offer H (add x Q)) X := by
    intro y h
    rcases h with h | rfl | h
    · exact thin y (.inl h)
    · exact out
    · exact thin y (.inr h)
  have w := promote M B U V X _ more sub x t (.inr (.inr (.inl rfl))) disjoint win
  by_cases h : query M B A (offer H (add x Q)) x t
  · exact .inl h
  · exact .inr (by simp [extra,h,w])

/-- An old global certificate need not win in this local problem.
Its contraction cannot introduce a new external winner. -/
theorem reanchor (M : Rank α) (C W : Mask α) (x : α) (t : List α)
    (win : pick M (FlexibleBlock.both C W) allItems x t) :
    takeItem M allItems x t ∧ pick M C allItems x t ∧ ¬W x := by
  have h := FlexibleBlock.under M C W x t win
  exact ⟨h.1, ⟨trivial,Rank.smaller (fun _ e => e.imp_left Or.inl) win.2⟩, h.2.2⟩

/-- Total number of certificates, counting the old ones only once.
H is the base count, u is the residual rank before old certificates,
a the old certificates outside H, v the new internal winners. -/
theorem certificates {H u a v z actual missing r : Nat}
    (rank : r = H + u) (drop : u ≤ a + actual)
    (ext : actual ≤ v + z) (rem : missing + H + a + v = r) :
    missing ≤ z := by omega

/-- Per level expected total child size, in one polarity. Two calls
train at rate sqrt p, then one solves the pilot. Here q bounds
    both that rate and the pilot thinning probability. -/
theorem volume {m p q first second third : Rat} (nonneg : 0 ≤ m)
    (hq : 0 ≤ q) (rate : p ≤ q) (a : first ≤ (p+q)*m) (b : second ≤ (p+q)*m)
    (c : third ≤ (3*p+q)*m) :
    first ≤ 4*q*m ∧ second ≤ 4*q*m ∧ third ≤ 4*q*m := by
  have := Rat.mul_nonneg (show 0 ≤ q-p by grind) nonneg
  have hp := Rat.mul_nonneg hq nonneg
  grind

end
end LinearMatroid.FreshBlocks
