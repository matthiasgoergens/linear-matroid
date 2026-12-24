import LinearMatroid.Freeze

/-! Splitting a sequence of matroid slices at a repeated projected flat.
Ranks are in the minor after unused basis coordinates have been contracted. -/
namespace LinearMatroid.FlatPacking
open Freeze
variable {α : Type}

def inc (M : Rank α) (A X : Mask α) := M.r (join A X) - M.r A

section
variable (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
include xs full

theorem expansion (A X : Mask α) :
    M.r (join A X) = M.r A + inc M A X := by
  have h := LocalOrder.total M A X xs
  rw [show LocalOrder.pool A X xs = join A X by
    funext x; simp [LocalOrder.pool,join,seen,full]] at h
  unfold inc
  omega

theorem falling {A B : Mask α} (ab : Sub A B) (X : Mask α) :
    inc M B X ≤ inc M A X := by
  have := dr M xs full ab X
  unfold inc
  omega

/-- Equality on a whole block forces equality on every subset. -/
theorem subsetEq {A B X : Mask α} (ab : Sub A B)
    (eq : inc M A X = inc M B X) (Y : Mask α) (yx : Sub Y X) :
    inc M A Y = inc M B Y := by
  have h := dr M xs full (A := join A Y) (B := join B Y)
    (fun i e => Or.imp (ab i) id e) X
  have simpX (U : Mask α) : join (join U Y) X = join U X := by
    funext i
    exact propext ⟨fun e => e.elim (fun f => f.elim Or.inl (fun g => Or.inr (yx i g)))
      Or.inr, fun e => e.elim (fun f => Or.inl (Or.inl f)) Or.inr⟩
  rw [simpX,simpX] at h
  have ha := expansion M xs full A X
  have hb := expansion M xs full B X
  have hc := falling M xs full ab Y
  unfold inc at *
  omega

/-- Contract the spacer S. B spans R over S, and B loses no rank
on adding the earlier part P. Every subset of R therefore contributes
its original right-hand rank even with an arbitrary left subset. -/
theorem separate (P S B R : Mask α) (br : Sub B R)
    (span : M.r (join S R) = M.r (join S B))
    (free : inc M S B = inc M (join S P) B)
    (X Y : Mask α) (xp : Sub X P) (yr : Sub Y R) :
    M.r (join (join S X) Y) = M.r S + inc M S X + inc M (join S P) Y := by
  have sp : Sub S (join S P) := fun _ h => Or.inl h
  have h := falling M xs full sp R
  have mono (U : Mask α) : inc M U B ≤ inc M U R := by
    have b := expansion M xs full (join U B) R
    rw [show join (join U B) R = join U R by
      funext i; apply propext
      exact ⟨fun e => e.elim (fun f => f.elim Or.inl (fun g => Or.inr (br i g)))
        Or.inr, fun e => e.elim (fun f => Or.inl (Or.inl f)) Or.inr⟩] at b
    unfold inc
    omega
  have eq : inc M S R = inc M (join S P) R := by
    have a := mono (join S P)
    have b : inc M S R = inc M S B := by unfold inc; rw [span]
    omega
  have y := subsetEq M xs full sp eq Y yr
  have a := falling M xs full (A := S) (B := join S X) (fun _ e => Or.inl e) Y
  have b := falling M xs full (A := join S X) (B := join S P)
    (fun i e => Or.imp id (xp i) e) Y
  rw [expansion M xs full (join S X) Y, expansion M xs full S X]
  omega

/-- If the spacer increment stays flat over a slice, contracting it
does not change a single rank of that slice. -/
theorem preserve (A T S : Mask α)
    (flat : inc M A S = inc M (join A T) S) (Y : Mask α) (yt : Sub Y T) :
    inc M (join A S) Y = inc M A Y := by
  have a := falling M xs full (A := A) (B := join A Y) (fun _ e => Or.inl e) S
  have b := falling M xs full (A := join A Y) (B := join A T)
    (fun i e => Or.imp id (yt i) e) S
  have h := expansion M xs full A S
  have i := expansion M xs full (join A Y) S
  have j := expansion M xs full A Y
  have k := expansion M xs full (join A S) Y
  rw [show join (join A Y) S = join (join A S) Y by
    funext x; simp [join, or_left_comm, or_comm]] at i
  omega
end

theorem plateau (f : Nat → Nat) (m : Nat) (budget : f 0 < f m + m)
    (down : ∀ i, i < m → f (i+1) ≤ f i) :
    ∃ i, i < m ∧ f i = f (i+1) := by
  apply Classical.byContradiction
  intro h
  have strict (i : Nat) (hi : i < m) : f (i+1) < f i := by
    have := down i hi
    have hn : f i ≠ f (i+1) := fun e => h ⟨i,hi,e⟩
    omega
  have aux (k : Nat) (hk : k ≤ m) : f k + k ≤ f 0 := by
    induction k with
    | zero => omega
    | succ k ih =>
      have a := ih (by omega)
      have b := strict k (by omega)
      omega
  have := aux m (by omega)
  omega

/-- The split actually used in packing. The masks T i are the left
slices, P their cumulative unions, S the spacer, B the tail bases and
R the tail. The budget bounds spacer nullity in its own slice. -/
theorem pack (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (P T : Nat → Mask α) (m : Nat) (S B R : Mask α)
    (step : ∀ i, i < m → P (i+1) = join (P i) (T i))
    (incl : ∀ i, i ≤ m → Sub (P i) (P m))
    (budget : inc M (P 0) S < inc M (P m) S + m)
    (br : Sub B R) (span : M.r (join S R) = M.r (join S B))
    (free : inc M S B = inc M (join S (P m)) B) :
    ∃ i, i < m ∧ ∀ Y Z, Sub Y (T i) → Sub Z R →
      inc M (join S (P i)) (join Y Z) =
        inc M (P i) Y + inc M (join S (P m)) Z := by
  obtain ⟨i,hi,h⟩ := plateau (fun j => inc M (P j) S) m budget (by
    intro j hj
    rw [step j hj]
    exact falling M xs full (fun _ a => Or.inl a) S)
  rw [step i hi] at h
  refine ⟨i,hi,?_⟩
  intro Y Z yt zr
  have sub : Sub (join (P i) Y) (P m) := by
    have a := incl (i+1) (by omega)
    rw [step i hi] at a
    exact fun x b => a x (Or.imp id (yt x) b)
  have a := separate M xs full (P m) S B R br span free (join (P i) Y) Z sub zr
  have b := expansion M xs full S (join (P i) Y)
  have c := preserve M xs full (P i) (T i) S h Y yt
  rw [show join (P i) S = join S (P i) by funext x; simp [join, or_comm]] at c
  have d := expansion M xs full (join S (P i)) Y
  have e := expansion M xs full (join S (P i)) (join Y Z)
  rw [show join (join S (P i)) (join Y Z) =
      join (join S (join (P i) Y)) Z by funext x; simp [join, or_assoc]] at e
  rw [show join (join S (P i)) Y =
      join S (join (P i) Y) by funext x; simp [join, or_assoc]] at d
  omega

end LinearMatroid.FlatPacking
