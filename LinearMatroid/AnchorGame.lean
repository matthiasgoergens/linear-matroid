import Std

/-! An extreme placement adversary for deterministic full-row queries. -/
namespace LinearMatroid.AnchorGame

/-- Timestamp 0 means unqueried. Winners are revealed in increasing
timestamp, followed by the unseen winners, unseen losers and the
queried losers in reverse timestamp. Break residual ties by label. -/
def key (n t : Nat) (win : Bool) :=
  if win then (if t = 0 then n+1 else t)
  else (if t = 0 then n+2 else 2*n+3-t)

/-- One queried endpoint can be compared to every other label without
knowing any later membership answers. -/
theorem answer (n t s : Nat) (w v : Bool) (ht : 0 < t) (cap : t ≤ n)
    (other : s = 0 ∨ t < s) (bound : s ≤ n) :
    key n t w < key n s v ↔ w = true := by
  unfold key
  cases w <;> cases v <;> simp <;> grind

theorem separates (n t s : Nat) (a : t ≤ n) (b : s ≤ n) :
    key n t true < key n s false := by
  simp [key]
  grind

/-- Add the fixed-strategy inequality over disjoint copies. -/
theorem amplify (blocks : List (Nat × Nat))
    (h : ∀ p ∈ blocks, 5 ≤ p.1 + 2*p.2) :
    5*blocks.length ≤ (blocks.map Prod.fst).sum + 2*(blocks.map Prod.snd).sum := by
  induction blocks with
  | nil => simp
  | cons p ps ih =>
    have := h p (by simp)
    specialize ih (fun z u => h z (by simp [u]))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

end LinearMatroid.AnchorGame
