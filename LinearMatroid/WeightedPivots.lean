import LinearMatroid.TwoSampleLift

/-! The same labels run twice. In the second run each label carries its
group minimum's weight. Even one rejected copy pays for a certificate. -/
namespace LinearMatroid.Two.Weighted
open Offline Sample
open TwoEndpoints (Counts)

/-- Both thresholds are strict on the low side. Multiple copies can
straddle a pop, hence live and rejected need not be exclusive. -/
structure Good (u v : View) : Prop where
  before : u.lo.live ≤ v.lo.live
  l : u.lo.live ≤ u.hi.live
  r : u.lo.rejected ≤ u.hi.rejected
  l' : v.lo.live ≤ v.hi.live
  r' : v.lo.rejected ≤ v.hi.rejected
  guard : Protect u v

def add (u v : View) : View := ⟨plus u.lo v.lo,plus u.hi v.hi⟩

theorem combine {u v a b : View} (h : Good u v) (g : Good a b) :
    Good (add u a) (add v b) := by
  rcases h with ⟨_,_,_,_,_,⟨x,y⟩⟩
  rcases g with ⟨_,_,_,_,_,⟨z,t⟩⟩
  simp only [View.live,View.rej] at x y z t
  refine ⟨?_,?_,?_,?_,?_,⟨?_,?_⟩⟩ <;> simp only [add,plus,View.live,View.rej] <;> omega

theorem pop {u v : View} (h : Good u v) (k n : Nat) :
    Good (more u k n) (more v k n) := by
  rcases h with ⟨_,_,_,_,_,⟨x,y⟩⟩
  simp only [View.live,View.rej] at x y
  refine ⟨?_,?_,?_,?_,?_,⟨?_,?_⟩⟩ <;> simp only [more,View.live,View.rej] <;> omega

def arrives (xs : IDs) (w : Weight) (x : Nat) : View :=
  ⟨⟨xs.length,0,xs.countP (cheap w (w x)),0⟩,
   ⟨xs.length,0,xs.countP (cheap w (w x+1)),0⟩⟩

/-- Local hypotheses for an arbitrary pair of cuts. -/
def Together (w v : Weight) (x y : Nat) : Tree → Prop
  | .nil => True
  | .join s t => Together w v x y s ∧ Together w v x y t
  | .batch s xs _ _ => Together w v x y s ∧
      ((∃ i ∈ xs, v i = v y) → x ∈ xs)

private theorem jump (xs : IDs) (w : Weight) (x : Nat) :
    (arrives xs w x).lo.live ≤ (arrives xs w x).hi.live ∧
    ((arrives xs w x).live ↔ ∃ i ∈ xs, w i = w x) := by
  induction xs with
  | nil => simp [arrives,View.live]
  | cons a xs ih =>
    rw [show (∃ i ∈ a :: xs, w i = w x) ↔ w a = w x ∨ ∃ i ∈ xs, w i = w x by
      simp only [List.mem_cons]; constructor
      · rintro ⟨i,rfl|hi,h⟩
        · exact .inl h
        · exact .inr ⟨i,hi,h⟩
      · rintro (h|⟨i,hi,h⟩)
        · exact ⟨a,.inl rfl,h⟩
        · exact ⟨i,.inr hi,h⟩]
    simp only [arrives,View.live,List.countP_cons,cheap,
      decide_eq_true_eq] at *
    rw [← ih.2]
    split <;> split <;> omega

theorem transfer (s : Tree) (w v : Weight) (x y : Nat)
    (low : ∀ i ∈ ids s, v i ≤ w i) (le : w x ≤ v y)
    (together : Together w v x y s) :
    Good (view s w x) (view s v y) := by
  induction s with
  | nil =>
    refine ⟨?_,?_,?_,?_,?_,⟨?_,?_⟩⟩ <;> simp [view,eval,View.live,View.rej]
  | join s t ih jh =>
    simp only [ids,List.forall_mem_append,Together] at low together
    exact combine (ih low.1 together.1) (jh low.2 together.2)
  | batch s xs k j ih =>
    simp only [ids,List.forall_mem_append,Together] at low together
    obtain ⟨a,b⟩ := jump xs w x
    obtain ⟨c,d⟩ := jump xs v y
    have small : (arrives xs w x).lo.live ≤ (arrives xs v y).lo.live := by
      have z := low.2
      clear low together a b c d
      induction xs with
      | nil => exact Nat.le_refl _
      | cons i xs rec =>
        rw [List.forall_mem_cons] at z
        have r := rec z.2
        have := z.1
        simp only [arrives,List.countP_cons,cheap,decide_eq_true_eq] at r ⊢
        split <;> split <;> omega
    have g : Good (arrives xs w x) (arrives xs v y) :=
      ⟨small,a,Nat.le_refl _,c,Nat.le_refl _,⟨fun h => h,
        fun h => .inr (b.mpr ⟨x,together.2 (d.mp h),rfl⟩)⟩⟩
    have e := pop (combine (ih low.1 together.1) g) k (size s + xs.length - k - j)
    obtain ⟨e1,e2,e3,e4,e5,⟨e6,e7⟩⟩ := e
    refine ⟨?_,?_,?_,?_,?_,⟨?_,?_⟩⟩ <;>
      simp only [View.live,View.rej,view,eval,act,more,add,plus,arrives,size_eq,Nat.add_zero] at * <;>
      assumption

theorem one_copy (s : Tree) (w v : Weight) (x y : Nat)
    (low : ∀ i ∈ ids s, v i ≤ w i) (le : w x ≤ v y)
    (together : Together w v x y s) (first : hit v s y) : hit w s x :=
  (transfer s w v x y low le together).guard.rejected first

end LinearMatroid.Two.Weighted
