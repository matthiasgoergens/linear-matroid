import LinearMatroid.LocalOrder

/-! Worst uniform rank deficit on an interval. The first argument of vol
is the contracted set. A list may be presented in any order for rank. -/
namespace LinearMatroid.PacketDefect
open LocalOrder
variable {α : Type}

def vol (M : Rank α) (C : Mask α) (xs : List α) :=
  M.r (pool C allItems xs) - M.r C

def Bound (M : Rank α) (C : Mask α) (xs : List α) (d : Nat) :=
  ∀ ys : List α, ys.Nodup → (∀ x ∈ ys, x ∈ xs) →
    min ys.length (vol M C xs) ≤ vol M C ys + d

theorem count (M : Rank α) (C : Mask α) (xs : List α) :
    vol M C xs = tally (pick M C allItems) xs ∧
    M.r C + vol M C xs = M.r (pool C allItems xs) ∧ vol M C xs ≤ xs.length := by
  have := total M C allItems xs
  have h : tally (pick M C allItems) xs ≤ xs.length := by
    clear this
    induction xs with
    | nil => simp [tally]
    | cons a t ih => rw [tally,List.length_cons]; split <;> omega
  unfold vol
  omega

theorem join (M : Rank α) (C : Mask α) (xs ys : List α) :
    vol M C (xs ++ ys) = vol M C xs + vol M (pool C allItems xs) ys := by
  have e : pool C allItems (xs ++ ys) = pool (pool C allItems xs) allItems ys := by
    funext x
    simp [pool,seen,allItems,or_assoc]
  have a := (count M C (xs ++ ys)).2.1
  rw [e] at a
  have b := (count M C xs).2.1
  have c := (count M (pool C allItems xs) ys).2.1
  omega

/-- The cheap part is contracted and the dear part deleted. -/
theorem trim {M : Rank α} {C : Mask α} {xs : List α} {d : Nat}
    (b : Bound M C xs d) (nd : xs.Nodup) (cheap mid dear : List α)
    (eq : xs = cheap ++ mid ++ dear) :
    Bound M (pool C allItems cheap) mid d := by
  subst xs
  intro ys hy sub
  have dis : (cheap ++ ys).Nodup := by
    simp only [List.nodup_append] at nd ⊢
    exact ⟨nd.1.1,hy,fun x hx y h => nd.1.2.2 x hx y (sub y h)⟩
  have a := b (cheap ++ ys) dis (by
    intro x hx
    simp only [List.mem_append] at hx ⊢
    exact Or.inl (hx.imp_right (sub x)))
  rw [List.length_append,join M C (cheap ++ mid) dear,join M C cheap mid,
      join M C cheap ys] at a
  have := (count M C cheap).2.2
  omega

/-- Lists in the scan are dear first. Selecting the rank cheapest misses
at most d greedy winners, precisely the winners from the dear prefix. -/
theorem select {M : Rank α} {C : Mask α} {d : Nat} (dear cheap : List α)
    (nd : (dear ++ cheap).Nodup) (b : Bound M C (dear ++ cheap) d)
    (k : cheap.length = vol M C (dear ++ cheap)) :
    tally (pick M (pool C allItems cheap) allItems) dear ≤ d := by
  have a := b cheap (List.nodup_append.mp nd).2.1
    (fun x hx => List.mem_append.mpr (.inr hx))
  have e : vol M C (dear ++ cheap) = vol M C (cheap ++ dear) := by
    have u : pool C allItems (dear ++ cheap) = pool C allItems (cheap ++ dear) := by
      funext x
      simp [pool,seen,allItems,or_comm]
    unfold vol
    rw [u]
  rw [join M C cheap dear] at e
  rw [← (count M (pool C allItems cheap) dear).1]
  omega

end LinearMatroid.PacketDefect
