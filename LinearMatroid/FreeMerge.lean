import LinearMatroid.CappedMerge
import LinearMatroid.Freeze

/-! Exact greedy loss at an ordered free product split.
Lists run expensive to cheap. No representability hypothesis. -/
namespace LinearMatroid.FreeMerge
open Classical CappedMerge
noncomputable section
variable {α : Type}

def upper (M : Rank α) (A : Mask α) : Bits α :=
  fun x t => ¬ A x ∨ takeItem M A x t

def lower (M : Rank α) (A : Mask α) : Bits α :=
  fun x t => LocalOrder.pick M A allItems x t

theorem bracket (M : Rank α) (A : Mask α) (x : α) (t : List α) :
    (lower M A x t → takeItem M allItems x t) ∧
    (takeItem M allItems x t → upper M A x t) := by
  constructor
  · intro h
    exact ⟨trivial,Rank.smaller (fun _ e => Or.inr e) h.2⟩
  · intro h
    by_cases a : A x
    · exact .inr (restrict_take (fun _ _ => trivial) a h)
    · exact .inl a

theorem highCount (M : Rank α) (A : Mask α) (xs : List α) :
    M.r A + tally (lower M A) xs = M.r (LocalOrder.pool A allItems xs) :=
  LocalOrder.total M A allItems xs

theorem lowCount (M : Rank α) (A : Mask α) (xs : List α) :
    tally (upper M A) xs = M.r (seen A xs) + sizeOfMask (fun x => ¬ A x) xs := by
  rw [← greedy_rank]
  induction xs with
  | nil => rfl
  | cons x t ih =>
    have : takeItem M A x t → A x := And.left
    simp only [tally,sizeOfMask,upper] at *
    grind

variable (G U L : Bits α) (q : Nat)

def bill (xs : List α) := min (tally U xs) (q + tally L xs)
def pick : Bits α := fun x t => bill U L q t < bill U L q (x::t)

theorem count (xs : List α) : tally (pick U L q) xs = bill U L q xs := by
  induction xs with
  | nil => simp [bill,tally]
  | cons x t ih =>
    rw [tally,ih]
    simp only [pick,bill,tally]
    split <;> split <;> split <;> omega

/-- Before the two counts meet, all true winners are predicted.
Afterwards the prediction never gains a false positive. -/
theorem peak (xs : List α)
    (ok : ∀ x t, (L x t → G x t) ∧ (G x t → U x t)) :
    (∃ t a, xs = a ++ t ∧
      miss (pick U L q) G xs + tally G t = bill U L q t) ∧
    (∀ t a, xs = a ++ t →
      bill U L q t ≤ tally G t + miss (pick U L q) G xs) ∧
    (tally U xs ≤ q + tally L xs →
      miss (pick U L q) G xs + tally G xs = bill U L q xs) := by
  induction xs with
  | nil =>
    refine ⟨⟨[],[],rfl,by simp [miss,tally,bill]⟩,?_,by simp [miss,tally,bill]⟩
    intro t a eq
    simp at eq
    simp [eq.2,bill,tally]
  | cons x s ih =>
    obtain ⟨⟨t,a,e,w⟩,cap,last⟩ := ih
    have prev := cap s [] rfl
    have step := ok x s
    have localStep :
        bill U L q (x::s) ≤ tally G (x::s) + miss (pick U L q) G (x::s) ∧
        miss (pick U L q) G s ≤ miss (pick U L q) G (x::s) ∧
        (tally U (x::s) ≤ q + tally L (x::s) →
          miss (pick U L q) G (x::s) + tally G (x::s) = bill U L q (x::s)) ∧
        (miss (pick U L q) G s = miss (pick U L q) G (x::s) ∨
          miss (pick U L q) G (x::s) + tally G (x::s) = bill U L q (x::s)) := by
      simp only [miss,pick,bill,tally] at prev last ⊢
      by_cases u : U x s <;> by_cases l : L x s <;> by_cases g : G x s <;>
        simp [u,l,g] at step ⊢ <;> try omega
      all_goals split <;> omega
    refine ⟨?_,?_,localStep.2.2.1⟩
    · rcases localStep.2.2.2 with h | h
      · exact ⟨t,x::a,by simp [e],by rw [← h]; exact w⟩
      · exact ⟨x::s,[],rfl,h⟩
    · intro v b eq
      cases b with
      | nil => rw [← List.nil_append v,← eq]; exact localStep.1
      | cons y b =>
        have same := (List.cons.inj eq).2
        exact Nat.le_trans (cap v b same) (Nat.add_le_add_left localStep.2.1 _)

theorem transferRank (a x y k actual link : Nat)
    (room : x ≤ k) (span : a ≤ y)
    (identity : actual = x+a+link) :
    min (x+y) (k+a) - actual = min (k-x) (y-a) - link := by omega

end
end LinearMatroid.FreeMerge

namespace LinearMatroid.FreeMerge
open Classical CappedMerge
noncomputable section
variable {α : Type}

/-- A right label which is already a winner never needs a pool slot. -/
theorem formula (U L : Bits α) (q : Nat) (dom : ∀ x t, L x t → U x t)
    (x : α) (t : List α) :
    pick U L q x t ↔ L x t ∨
      (U x t ∧ ¬L x t ∧ tally U t < q + tally L t) := by
  have := dom x t
  simp only [pick,bill,tally]
  split <;> split <;> grind

/-- Changing only one child cannot increase its loss. At fixed high
branch the excess low count beyond the switch is discarded. -/
theorem stableLeft (U V L : Bits α) (q : Nat)
    (u : ∀ x t, L x t → U x t) (v : ∀ x t, L x t → V x t)
    (xs : List α) :
    miss (pick U L q) (pick V L q) xs ≤
      miss U V xs + ((tally V xs - (q+tally L xs)) - (tally U xs - (q+tally L xs))) := by
  induction xs with
  | nil => simp [miss,tally]
  | cons x t ih =>
    have a := u x t
    have b := v x t
    simp only [miss,tally,formula U L q u,formula V L q v] at ih ⊢
    by_cases i : U x t <;> by_cases j : V x t <;> by_cases k : L x t <;>
      simp [i,j,k] at ih a b ⊢ <;> try omega
    all_goals split <;> omega

theorem stableRight (U L K : Bits α) (q : Nat)
    (l : ∀ x t, L x t → U x t) (k : ∀ x t, K x t → U x t)
    (xs : List α) :
    miss (pick U L q) (pick U K q) xs + ((q+tally L xs - tally U xs) - (q+tally K xs - tally U xs)) ≤
      miss L K xs := by
  induction xs with
  | nil => simp [miss,tally]
  | cons x t ih =>
    have a := l x t
    have b := k x t
    simp only [miss,tally,formula U L q l,formula U K q k] at ih ⊢
    by_cases i : U x t <;> by_cases j : L x t <;> by_cases h : K x t <;>
      simp [i,j,h] at ih a b ⊢ <;> try omega
    all_goals split <;> omega

theorem stable (U V L K : Bits α) (q : Nat) (xs : List α)
    (ul : ∀ x t, L x t → U x t) (vl : ∀ x t, L x t → V x t)
    (vk : ∀ x t, K x t → V x t)
    (a : tally U xs = tally V xs) (b : tally L xs = tally K xs) :
    miss (pick U L q) (pick V K q) xs ≤ miss U V xs + miss L K xs := by
  have left := stableLeft U V L q ul vl xs
  have right := stableRight V L K q vl vk xs
  rw [a] at left
  rw [b] at right
  have := triangle (pick U L q) (pick V L q) (pick V K q) xs
  omega

end
end LinearMatroid.FreeMerge
