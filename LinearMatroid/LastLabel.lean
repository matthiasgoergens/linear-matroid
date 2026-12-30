import LinearMatroid.SplitSample
import LinearMatroid.PrivateCoins

/-! A sample with zero score supplies a Hall inequality on missing
labels. Probing a single unsampled label needs only an order threshold. -/
namespace LinearMatroid.LastLabel
open Classical LocalOrder PrivateCoins
noncomputable section
variable {α β : Type}

def covered (W : β → Mask α) (J : Mask β) : Mask α :=
  fun x => ∃ i, J i ∧ W i x

def missing (xs : List α) (S T : Mask α) := count xs (fun x => T x ∧ ¬ S x)

theorem hall (xs : List α) (rs : List β) (W : β → Mask α)
    (f : Mask α → Nat) (S : Mask α)
    (lip : ∀ T, f (union S T) ≤ f S + missing xs S T)
    (cert : ∀ J T, Sub (covered W J) T → count rs J ≤ f T)
    (zero : f S = 0) (J : Mask β) :
    count rs J ≤ missing xs S (covered W J) := by
  have a := cert J (union S (covered W J)) (fun _ h => Or.inr h)
  have b := lip (covered W J)
  omega

theorem last (W : β → Mask α) (f : Mask α → Nat) (S : Mask α)
    (cert : ∀ i T, Sub (W i) T → 0 < f T)
    (i : β) (x : α) (missingOne : ∀ y, W i y → ¬S y → y = x) :
    0 < f (add x S) := by
  apply cert i
  intro y h
  by_cases s : S y
  · exact Or.inr s
  exact Or.inl (missingOne y h s)

def inside (M : Rank α) (C U X : Mask α) (x : α) (t : List α) :=
  X x ∧ pick M C U x t

/-- Moving x earlier cannot reduce the count on its own side.
Lists are most expensive first. -/
theorem earlier (M : Rank α) (C U X : Mask α) (x y : α) (hx : X x)
    (pre t : List α) :
    tally (inside M C U X) (pre ++ x::y::t) ≤
    tally (inside M C U X) (pre ++ y::x::t) := by
  induction pre with
  | cons z pre ih =>
    have e : pool C U (pre ++ x::y::t) = pool C U (pre ++ y::x::t) := by
      funext w; simp [pool,seen]; grind
    have same : inside M C U X z (pre ++ x::y::t) = inside M C U X z (pre ++ y::x::t) := by
      simp only [inside,pick,e]
    simp only [List.cons_append,tally,same]
    exact Nat.add_le_add_left ih _
  | nil =>
    simp only [List.nil_append]
    by_cases hy : X y
    · have e : pool C U (x::y::t) = pool C U (y::x::t) := by
        funext w; simp [pool,seen]; grind
      have a := total M C U (x::y::t)
      have b := total M C U (y::x::t)
      rw [e] at a
      simp only [tally,inside,hx,hy,true_and] at *
      omega
    · have sub : pick M C U x (y::t) → pick M C U x t := by
        intro h
        refine ⟨h.1,Rank.smaller ?_ h.2⟩
        intro z hz
        exact Or.imp_right (fun a => ⟨List.mem_cons_of_mem _ a.1,a.2⟩) hz
      simp only [tally,inside,hx,hy,true_and,false_and,ite_false]
      grind

end
end LinearMatroid.LastLabel
