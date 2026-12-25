import LinearMatroid.PacketSplice

/-! Sampling predecessors removes the need for a public colouring. -/
namespace LinearMatroid.PacketAnchors
open Classical
noncomputable section
variable {α : Type}

/-- One vertex per transfer. A directed edge means the first target
would delay the second donor in a simultaneous splice. -/
def obstruct (p : α → α → Prop) (w t : α → Nat) (i j : α × α) :=
  (i.1 = j.2 ∨ p i.1 j.2) ∧ t j.2 < w i.1

theorem orientation {p : α → α → Prop} {w t : α → Nat} {i j : α × α}
    (sep : w i.1 < t i.2) (e : obstruct p w t i j) :
    t j.2 < t i.2 := Nat.lt_trans e.2 sep

/-- Each distinct blocking time is an anchor removed this round
from the donor's own pool, even if many targets share that time. -/
theorem source (pool : α → Mask α) (old new : Mask α)
    (w fine coarse : α → Nat)
    (attain : ∀ x, fine x = 0 ∨ ∃ a, old a ∧ pool x a ∧ fine x = w a)
    (lower : ∀ y a, new a → pool y a → w a ≤ coarse y)
    {x y : α} (sub : Sub (pool x) (pool y)) (late : coarse y < fine x) :
    ∃ a, old a ∧ ¬new a ∧ pool y a ∧ coarse y < w a ∧ fine x = w a := by
  rcases attain x with h|⟨a,s,e,k⟩
  · omega
  have inside := sub a e
  exact ⟨a,s,fun h => by have := lower y a h inside; omega,inside,by omega,k⟩

open PacketSplice SwapComponents

/-- Both proxy clocks may have ties. The public ID stays fixed. -/
theorem witness {n : Nat} {id fine coarse s : α → Nat} {M : Rank α}
    (cap : ∀ z, id z < n) (low : ∀ z, coarse z ≤ s z) (high : ∀ z, s z ≤ fine z)
    (x y : α) (raised : s x = fine x) (kept : s y = coarse y)
    (sep : fine x < coarse y) (lost : ¬win M (key n id fine) x)
    (won : win M (key n id coarse) y) :
    key n id s x < key n id s y ∧ ¬win M (key n id s) x ∧ win M (key n id s) y := by
  refine ⟨(lt cap s x y).mpr (.inl (by omega)), ?_, ?_⟩
  · intro yes
    apply lost
    refine Rank.smaller (B := fun z => key n id s z < key n id s x) ?_ yes
    intro z hz
    have := high z
    rw [lt cap] at hz ⊢
    omega
  · refine Rank.smaller (B := fun z => key n id coarse z < key n id coarse y) ?_ won
    intro z hz
    have := low z
    rw [lt cap] at hz ⊢
    omega

/-- Red target times cannot delay donors for which every potentially
blocking timestamp is blue. -/
theorem compatible {p : α → α → Prop} {w t : α → Nat}
    (red : Nat → Prop) (edges : List (α × α)) (i j : α × α)
    (mi : i ∈ edges) (mj : j ∈ edges)
    (chosen : ∀ e ∈ edges, red (w e.1) ∧
      ∀ x, x = e.2 ∨ p x e.2 → t e.2 < w x → ¬red (w x)) :
    ¬obstruct p w t i j := by
  intro h
  exact (chosen j mj).2 i.1 h.1 h.2 (chosen i mi).1

/-- Union bound with red probability 1/(2k): multiply through by
4k². The bad mass is at most the number of distinct blocker times. -/
theorem redMass {k bad chosen total : Nat}
    (lt : bad < k) (bill : 2*k*total ≤ chosen + bad*total) :
    k*total ≤ chosen := by
  have := Nat.mul_le_mul_right total (Nat.le_of_lt lt)
  rw [Nat.mul_assoc] at bill
  omega

/-- Match coarse winners back by the largest chunk size. -/
theorem movement {coarse fine unmatched paid bad gap : Nat}
    (split : coarse = unmatched + paid)
    (top : unmatched ≤ gap) (inj : paid ≤ fine + bad) :
    coarse - fine ≤ gap + bad := by omega

/-- Add up one-sided increases along a sequence of packet counts. -/
theorem path (counts : List Nat) (r : Nat) :
    counts.getLastD r - r ≤
      ((counts.zip (r::counts)).map (fun z => z.1-z.2)).sum := by
  induction counts generalizing r with
  | nil => simp
  | cons a rest ih =>
    have h := ih a
    rw [List.zip_cons_cons,List.map_cons,List.sum_cons]
    cases rest <;> simp [List.getLastD] at h ⊢ <;> omega

/-- Cutting a packet at a guessed count adds at most the excess
count to the errors against a reference prefix, after charging
the discrepancy between the reference length and actual count. -/
theorem cutError {r f g out extra lost : Nat}
    (balance : r+extra = f+out)
    (cover : lost ≤ extra + (g-f)) :
    lost ≤ extra + out + (g-r) := by omega

end
end LinearMatroid.PacketAnchors
