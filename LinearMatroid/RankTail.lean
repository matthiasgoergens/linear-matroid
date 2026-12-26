import LinearMatroid.Freeze

/-! A contraction loses only the still unused part of its rank difference
on a late set of predicted rejections. The comparison order is expensive
first, so t contains the cheaper labels. -/
namespace LinearMatroid.RankTail
open Classical LocalOrder Freeze
noncomputable section
variable {α : Type}

def hits (P : Mask α) (Q : α → List α → Prop) :=
  tally (fun x t => P x ∧ Q x t)

theorem diff (M : Rank α) (C D J P : Mask α) (sub : Sub C D) (xs : List α) :
    hits P (pick M C J) xs + tally (pick M D J) xs ≤
      hits P (pick M D J) xs + tally (pick M C J) xs := by
  unfold hits
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    have imp (hx : pick M D J x xs) : pick M C J x xs :=
      ⟨hx.1, Rank.smaller (fun y w => Or.imp (sub y) id w) hx.2⟩
    simp only [tally]
    grind

def late (W P : Mask α) (xs : List α) :=
  ∀ x t, (∃ pre, xs = pre ++ x::t) → P x → ∀ y, W y → y ∈ t

theorem restrictLate (M : Rank α) (W J P : Mask α) (inside : Sub P J)
    (xs : List α) (order : late W P xs) :
    hits P (takeItem M allItems) xs ≤ hits P (pick M W J) xs := by
  unfold hits
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    have step : P x ∧ takeItem M allItems x xs → P x ∧ pick M W J x xs := by
      rintro ⟨hx,g⟩
      refine ⟨hx,inside _ hx,Rank.smaller ?_ g.2⟩
      intro y h
      exact ⟨h.elim (order x xs ⟨[],rfl⟩ hx y) (fun z => z.1),trivial⟩
    have rest := ih (fun z t e => by
      obtain ⟨p,h⟩ := e
      exact order z t ⟨x::p,by simp [h]⟩)
    simp only [tally]
    grind

/-- J may be much smaller than V. The two rank differences use
only the witnesses W and a convenient upper bound V on W ∪ J. -/
theorem bound (M : Rank α) (W J P H V : Mask α)
    (xs : List α) (full : ∀ x, x ∈ xs)
    (inside : Sub P J) (order : late W P xs) (big : Sub (join W J) V) :
    hits P (takeItem M allItems) xs + M.r W + M.r (join V H) ≤
      hits P (pick M (join W H) J) xs + M.r (join W H) + M.r V := by
  have a := restrictLate M W J P inside xs order
  have b := diff M W (join W H) J P (fun _ h => Or.inl h) xs
  have c := total M W J xs
  have d := total M (join W H) J xs
  have e := dr M xs full big H
  have e1 : pool W J xs = join W J := by funext x; simp [pool,join,seen,full]
  have e2 : pool (join W H) J xs = join (join W J) H := by
    funext x; simp [pool,join,seen,full]; grind
  rw [e1] at c
  rw [e2] at d
  omega

theorem growth (h e k start finish : Nat)
    (base : 2*h ≤ start+e) (steps : start+2*k ≤ finish)
    (top : finish ≤ 2*h+k+e) : k ≤ 2*e := by omega

theorem killed (h e k z r : Nat)
    (lower : k+z+h ≤ r+e) (upper : r ≤ k+h+e) : z ≤ 2*e := by omega

theorem chunk (h e x badW badJ w wh v vh rH : Nat)
    (tailBound : x+w+vh ≤ badJ+wh+v)
    (loss : badW+badJ ≤ 8*e)
    (witness : wh+h ≤ rH+w+badW+e)
    (high : v ≤ 3*h+e) (low : 4*h ≤ vh+e)
    (context : rH ≤ 2*h+3*e) : x ≤ 14*e := by omega

end
end LinearMatroid.RankTail
