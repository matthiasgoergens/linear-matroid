import LinearMatroid.RankBatch

/-! Simultaneous reserve certificates from prices on two-step paths. -/
namespace LinearMatroid.ReservePrices
open Classical ChainRange RangeUnion AnchorRounds BatchDistance BatchGraph
open LocalOrder Freeze RankBatch
noncomputable section
variable {α : Type} {p : Rel α} {a : α → Nat} {n : Nat}

/-- Public test using a relation of permitted endpoint comparisons. -/
def test (M : Rank α) (p links : Rel α) (R W : Mask α) :=
  ∀ z, ¬W z → ¬R z →
    let S := fun y => R y ∨ (W y ∧ ∀ x, ¬R x → p x y → links x z)
    M.r (add z S) ≤ M.r S

def widen (R : Mask α) (bad : List α) : Mask α := fun x => R x ∨ x ∈ bad

theorem bill (M : Rank α) (R : Mask α) (bad : List α) :
    M.r (widen R bad) ≤ M.r R + bad.length := by
  induction bad with
  | nil => simp [show widen R [] = R by funext x; simp [widen]]
  | cons x xs ih =>
    rw [show widen R (x::xs) = add x (widen R xs) by
      funext z; simp [widen,add]; grind, List.length_cons]
    have := (M.step x (widen R xs)).2
    omega

/-- Enlargement lets a failed row pay only once, even if it occurs
as a predecessor, a generator and a query in different tests. -/
theorem transfer (M : Rank α) (R W : Mask α) (bad : List α)
    {links learned : Rel α} (ok : test M p links R W)
    (cert : ∀ x z, ¬R x → ¬R z → x ∉ bad → z ∉ bad →
      links x z → learned x z) :
    test M p learned (widen R bad) W := by
  intro z out live
  apply Nat.le_of_not_gt
  intro h
  apply Nat.not_lt_of_ge (ok z out (fun r => live (.inl r)))
  refine Rank.smaller ?_ h
  intro y hy
  rcases hy with r | ⟨w,g⟩
  · exact .inl (.inl r)
  refine .inr ⟨w,?_⟩
  intro x hx xy
  exact cert x z (fun r => hx (.inl r)) (fun r => live (.inl r))
    (fun r => hx (.inr r)) (fun r => live (.inr r)) (g x (fun r => hx (.inl r)) xy)

/-- Prices are gaps. A physical label may play both endpoint roles. -/
def links (p : Rel α) (upper lower : α → Nat) : Rel α :=
  fun x z => p x z ∨ upper x ≤ lower z

theorem predict (M : Rank α) (R W : Mask α) (bad xs : List α)
    (full : ∀ x, x ∈ xs) (P : Strict p) (orig : Input p n a)
    (upper lower : α → Nat) (ok : test M p (links p upper lower) R W)
    (left : ∀ x, ¬R x → x ∉ bad → a x ≤ upper x)
    (right : ∀ z, ¬R z → z ∉ bad → lower z < a z) :
    ∃ u v, Batch p (fun x z => a x < a z ∧ ¬widen R bad z)
      (safe p a (widen R bad) W) u v ∧
      ∀ ys : List α, (∀ x, x ∈ ys) →
      (∀ x t, (∃ pre, ys = pre ++ x::t) → ∀ y, y ∈ t ↔ v y < v x) →
      sizeOfMask (charged M (widen R bad) W a) ys + M.r allItems ≤
        M.r R + bad.length + sizeOfMask W ys + sizeOfMask (gained M u v) ys := by
  have h := transfer (learned := fun x z => a x < a z) M R W bad ok (by
    intro x z rx rz bx bz e
    rcases e with l|l
    · exact orig.ord x z l
    have := left x rx bx
    have := right z rz bz
    omega)
  have s : supports M p a (widen R bad) W := by
    intro z out live
    apply Nat.le_of_not_gt
    intro t
    apply Nat.not_lt_of_ge (h z out live)
    refine Rank.smaller ?_ t
    intro y hy
    exact Or.imp id (fun w => ⟨w.1,out,live,w.2⟩) hy
  obtain ⟨u,v,c,d⟩ := RankBatch.bound M _ _ xs full P orig s
  refine ⟨u,v,c,?_⟩
  intro ys all sorted
  have := d ys all sorted
  have := bill M R bad
  omega

end
end LinearMatroid.ReservePrices
