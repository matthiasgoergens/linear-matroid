import LinearMatroid.ParallelSpan

/-! Local promotion tests. The contracted set W may include labels
from later blocks. V need not contain every outsider. -/
namespace LinearMatroid.LocalBatches
open Classical Freeze HiddenHierarchy LocalOrder MarkSpan BatchSpan ParallelSpan
noncomputable section
variable {α β γ : Type} {A B R : Rank α} {W K Y V : Mask α}
variable (xs : List α) (full : ∀ x, x ∈ xs)
include xs full

/-- Outside contractions can be switched when both are independent
extensions over the whole block after a shared prefix. -/
theorem stable (M : Rank α) {D E U T : Mask α} (de : Sub D E)
    (tu : Sub T U)
    (eq : M.r (join E U) + M.r D = M.r (join D U) + M.r E) :
    M.r (join E T) + M.r D = M.r (join D T) + M.r E := by
  have a := dr M xs full de T
  have b := dr M xs full (show Sub (join D T) (join E T) from
    fun z h => h.imp_left (de z)) U
  have absorb (C : Mask α) : join (join C T) U = join C U := by
    funext x
    have := tu x
    simp only [join]
    grind
  rw [absorb,absorb] at b
  omega

theorem localDeficit (dom : Dominates R A) (sub : Sub W Y)
    (same : A.r Y = R.r Y) (span : A.r (join W K) = A.r W)
    (yv : Sub (join Y K) V) (l : List α) (inside : Sub (pool W allItems l) V) :
    tally (pick R (join W K) allItems) l + R.r (join Y K) ≤
    tally (pick A W allItems) l + R.r V := by
  have eq : pick A (join W K) allItems = pick A W allItems := by
    funext x t; exact propext (virtualPick xs full A span x t)
  have a := total A (join W K) allItems l
  rw [eq] at a
  have := total R (join W K) allItems l
  have h := dom (pool (join W K) allItems l) V (fun x u => by
    rcases u with (u|u)|u
    · exact inside x (.inl u)
    · exact yv x (.inr u)
    · exact inside x (.inr u))
  have := mono A xs full (show Sub Y V from fun x u => yv x (.inl u))
  have := dr R xs full sub K
  have z := dom (fun _ => False) W (fun _ h => h.elim)
  rw [R.zero,A.zero] at z
  omega

theorem simultaneous (da : Dominates R A) (db : Dominates R B)
    (sub : Sub W Y) (ra : A.r Y = R.r Y) (rb : B.r Y = R.r Y)
    (sa : A.r (join W K) = A.r W) (sb : B.r (join W K) = B.r W)
    (yv : Sub (join Y K) V)
    (test : BatchCells.Test α β γ) (cs : List β) (bs : List α)
    (coins : ∀ b ∈ bs, test.row b ∈ cs)
    (good : ∀ b ∈ bs, BatchCells.Good test b)
    (run : ∀ C, ∃ l, Sub (pool W allItems l) V ∧
      BatchCells.bill test bs C ≤ errors A B W l) :
    bs.length ≤ 4 * (R.r V - R.r (join Y K)) := by
  rw [show 4 = 2*2 from rfl, Nat.mul_assoc]
  apply BatchCells.bound test cs bs coins good
  intro C
  obtain ⟨l,inside,le⟩ := run C
  have a := localDeficit xs full da sub ra sa yv l inside
  have b := localDeficit xs full db sub rb sb yv l inside
  have c := BatchSpan.count da db (join W K) l
  have ea : pick A (join W K) allItems = pick A W allItems := by
    funext x t; exact propext (virtualPick xs full A sa x t)
  have eb : pick B (join W K) allItems = pick B W allItems := by
    funext x t; exact propext (virtualPick xs full B sb x t)
  unfold errors at *
  rw [ea,eb] at c
  omega
end
end LinearMatroid.LocalBatches
