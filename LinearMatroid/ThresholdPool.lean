import LinearMatroid.CacheUnion

/-! Cache a short prefix of the largest thresholds at each key.
One boundary test moves overflowing keys to a shared pool. -/
namespace LinearMatroid.ThresholdPool

variable {α : Type}

/-- Occurrences have separate identities even at equal thresholds.
Every retained threshold is at least as high as every omitted one. -/
structure Cut (xs : List α) (hit : α → Prop) (cap : Nat) where
  top : List α
  rest : List α
  split : xs.Perm (top ++ rest)
  short : top.length ≤ cap
  full : rest ≠ [] → top.length = cap
  ordered : ∀ x ∈ rest, hit x → ∀ y ∈ top, hit y

def overflow {xs : List α} {hit : α → Prop} {cap : Nat} (c : Cut xs hit cap) :=
  c.top.length = cap ∧ ∀ x ∈ c.top, hit x

theorem safe {xs : List α} {hit : α → Prop} {cap : Nat}
    (c : Cut xs hit cap) (x : α) (mem : x ∈ xs) (h : hit x) :
    overflow c ∨ x ∈ c.top := by
  rcases List.mem_append.mp (c.split.mem_iff.mp mem) with top|rest
  · exact .inr top
  · exact .inl ⟨c.full (by intro e; simp [e] at rest),c.ordered x rest h⟩

theorem boundary {xs : List α} {hit : α → Prop} {cap : Nat}
    (c : Cut xs hit cap) (y : α) (mem : y ∈ c.top)
    (last : hit y → ∀ x ∈ c.top, hit x) :
    overflow c ↔ c.top.length = cap ∧ hit y :=
  ⟨fun h => ⟨h.1,h.2 y mem⟩, fun h => ⟨h.1,last h.2⟩⟩

theorem charge {xs : List α} {hit : α → Prop} {cap : Nat}
    [DecidablePred hit] (c : Cut xs hit cap) (h : overflow c) :
    cap ≤ (xs.filter hit).length := by
  have same : c.top.filter hit = c.top := by
    apply List.filter_eq_self.mpr
    intro x hx
    simpa using h.2 x hx
  rw [(c.split.filter _).length_eq,List.filter_append,same,List.length_append,h.1]
  omega

/-- With price k^12, the second phase can have k^8 R rows and
k^8 expected extra flags per row. At cap k^5 the pool still
fits k^11 R. -/
theorem pool (k R m flags heavy : Nat) (hk : 0 < k)
    (rows : m ≤ k^8*R) (bill : flags ≤ k^8*m) (high : k^5*heavy ≤ flags) :
    heavy ≤ k^11*R := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k^5 by exact Nat.pow_pos hk)
  have := Nat.mul_le_mul_left (k^8) rows
  grind

end LinearMatroid.ThresholdPool
