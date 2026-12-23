import LinearMatroid.TwoSampleBlock
import LinearMatroid.TwoScale
import LinearMatroid.TwoFacts

/-! Transfer of a labelled implication through arbitrary future merges
and removals. All statuses are read directly from jumps in Two.eval. -/
namespace LinearMatroid.Two.Sample
open Offline
open TwoEndpoints (Counts)

/-- Counts just before and just after one key enters the threshold. -/
structure View where
  lo : Counts
  hi : Counts

def view (s : Tree) (w : Weight) (x : Nat) : View :=
  ⟨eval (cheap w (w x)) s,eval (cheap w (w x+1)) s⟩

def View.live (u : View) := u.lo.live < u.hi.live
def View.rej (u : View) := u.lo.rejected < u.hi.rejected

structure Protect (u v : View) : Prop where
  rejected : v.rej → u.rej
  undecided : v.live → u.rej ∨ u.live

def more (v : View) (k n : Nat) : View :=
  ⟨⟨n,v.lo.rejected + min k v.lo.live,min n (v.lo.live-k),0⟩,
   ⟨n,v.hi.rejected + min k v.hi.live,min n (v.hi.live-k),0⟩⟩

/-- The one step at which a representative is rejected is paid for
by the floor. Protection against all preceding maximum removals is
paid for by the ceiling of the live size. -/
theorem propagate {u v : View} (k n : Nat) (h : Protect u v)
    (mon : u.lo.live ≤ u.hi.live) (cnt : u.lo.rejected ≤ u.hi.rejected) (small : u.lo.live ≤ 4*v.lo.live) :
    Protect (more u k n) (more v (k/4) ((n+3)/4)) := by
  have stay (r : u.rej) : (more u k n).rej := by
    simp only [View.rej,more] at r ⊢
    omega
  constructor
  · intro d
    by_cases r : v.rej
    · exact stay (h.rejected r)
    have j : v.live ∧ v.lo.live < k/4 := by
      simp only [View.rej,View.live,more] at r d ⊢
      omega
    rcases h.undecided j.1 with f|f
    · exact stay f
    have := j.2
    simp only [View.live,View.rej,more] at f ⊢
    -- When the two thresholds agree on the previous rejected count,
    -- their difference now comes from the newly rejected live keys.
    omega
  · intro d
    have j : v.live ∧ v.lo.live - k/4 < (n+3)/4 := by
      simp only [View.live,more] at d ⊢
      omega
    rcases h.undecided j.1 with f|f
    · exact .inl (stay f)
    have := j.2
    simp only [View.live,View.rej,more] at f ⊢
    omega


theorem mono (s : Tree) (w : Weight) (i j : Nat) (h : i ≤ j) :
    (eval (cheap w i) s).live ≤ (eval (cheap w j) s).live ∧
    (eval (cheap w i) s).rejected ≤ (eval (cheap w j) s).rejected := by
  induction s with
  | nil => simp [eval]
  | join a b u v => simp only [eval,plus]; omega
  | batch t xs k m ih =>
    have bound : xs.countP (cheap w i) ≤ xs.countP (cheap w j) := by
      induction xs with
      | nil => exact Nat.le_refl _
      | cons x xs ih =>
        simp only [List.countP_cons,cheap,decide_eq_true_eq] at *
        split <;> split <;> omega
    simp only [eval,act,size_eq]
    omega

def Same (u v : View) := (u.rej ↔ v.rej) ∧ (u.live ↔ v.live)

theorem Protect.of_same {u v p q : View} (h : Protect u v)
    (e : Same p u) (f : Same q v) : Protect p q :=
  ⟨fun r => e.1.mpr (h.rejected (f.1.mp r)),fun l =>
    (h.undecided (f.2.mp l)).imp e.1.mpr e.2.mpr⟩

theorem absent {s : Tree} {w : Weight} {x : Nat} (inj : injective w) (hx : x ∉ ids s) :
    (view s w x).lo = (view s w x).hi := by
  apply eq_on
  intro y hy
  have ne : w x ≠ w y := fun e => hx (inj x y e ▸ hy)
  simp [cheap]; omega

theorem join_left {s t : Tree} {w : Weight} {x : Nat} (inj : injective w) (hx : x ∉ ids t) :
    Same (view (.join s t) w x) (view s w x) := by
  have e := absent inj hx
  simp only [Same,view,View.rej,View.live,eval,plus] at e ⊢
  rw [e]; simp

theorem join_right {s t : Tree} {w : Weight} {x : Nat} (inj : injective w) (hx : x ∉ ids s) :
    Same (view (.join s t) w x) (view t w x) := by
  have e := absent inj hx
  simp only [Same,view,View.rej,View.live,eval,plus] at e ⊢
  rw [e]; simp

def span (s t : Tree) (w : Weight) := ∀ i, (eval (cheap w i) s).live ≤ 4*(eval (cheap w i) t).live

theorem pop {s t : Tree} {w : Weight} {x y : Nat} {k j m : Nat}
    (h : Protect (view s w x) (view t w y)) (le : w x ≤ w y)
    (g : span s t w)
    (cap : size t - k/4 - m = (size s - k - j + 3)/4) :
    Protect (view (.batch s [] k j) w x) (view (.batch t [] (k/4) m) w y) := by
  have bound := Nat.le_trans (mono s w _ _ le).1 (g _)
  have inc := mono s w (w x) (w x+1) (by omega)
  apply (propagate k (size s-k-j) h inc.1 inc.2 bound).of_same
  · simp [Same,View.live,View.rej,more,view,eval,act,size_eq]
  · simp [Same,View.live,View.rej,more,view,eval,act,size_eq,cap]

end LinearMatroid.Two.Sample
