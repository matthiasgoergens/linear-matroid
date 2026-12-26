import LinearMatroid.MarkSpan
import LinearMatroid.BatchCells

/-! Charge only the additional R rank exposed in the portion of an
interleaving where the two predictions are being tested. -/
namespace LinearMatroid.BatchSpan
open Classical InversionMatch Restart MarkSpan LocalOrder Freeze HiddenHierarchy
noncomputable section
variable {α β γ : Type} {A B R : Rank α}

def errors (A B : Rank α) (U : Mask α) (l : List α) :=
  tally (fun x t => ¬ (pick A U allItems x t ↔ pick B U allItems x t)) l

theorem count (da : Dominates R A) (db : Dominates R B)
    (U : Mask α) (l : List α) :
    errors A B U l + tally (pick A U allItems) l + tally (pick B U allItems) l ≤
      2 * tally (pick R U allItems) l := by
  induction l with
  | nil => simp [errors,tally]
  | cons x t ih =>
    have inc {M : Rank α} (dom : Dominates R M) (a : pick M U allItems x t) :
        pick R U allItems x t := by
      have := dom (pool U allItems t) (add x (pool U allItems t)) (fun _ => Or.inr)
      exact ⟨trivial,by have := a.2; omega⟩
    have := inc da
    have := inc db
    simp only [errors,tally] at *
    grind

/-- U is the fixed Q prefix. V includes Y and all labels relevant to
any of the coin tests. The test order l may depend on the coins. -/
theorem cost (xs : List α) (full : ∀ x, x ∈ xs)
    (da : Dominates R A) (db : Dominates R B) (q : Order α)
    (same : win A q = win B q) (j : Nat) (V : Mask α)
    (contains : Sub (join (win A q) (pref q j)) V)
    (l : List α) (sub : Sub (pool (pref q j) allItems l) V) :
    errors A B (pref q j) l ≤ 2 * (R.r V - R.r (join (win A q) (pref q j))) := by
  have ca := fill da (win A q) rfl j
  have cb := fill db (win A q) same j
  have := mono A xs full contains
  have := mono B xs full contains
  have := da _ _ sub
  have := db _ _ sub
  have := LocalOrder.total A (pref q j) allItems l
  have := LocalOrder.total B (pref q j) allItems l
  have := LocalOrder.total R (pref q j) allItems l
  have := count da db (pref q j) l
  omega

/-- Each displaced label depends on its own row coin in one scan
and is independent of that coin in the other. -/
theorem batch (xs : List α) (full : ∀ x, x ∈ xs)
    (da : Dominates R A) (db : Dominates R B) (q : Order α)
    (same : win A q = win B q) (j : Nat) (V : Mask α)
    (contains : Sub (join (win A q) (pref q j)) V)
    (test : BatchCells.Test α β γ) (cs : List β) (bs : List α)
    (coins : ∀ b ∈ bs, test.row b ∈ cs)
    (good : ∀ b ∈ bs, BatchCells.Good test b)
    (run : ∀ C, ∃ l, Sub (pool (pref q j) allItems l) V ∧
      BatchCells.bill test bs C ≤ errors A B (pref q j) l) :
    bs.length ≤ 4 * (R.r V - R.r (join (win A q) (pref q j))) := by
  rw [show 4 = 2*2 from rfl, Nat.mul_assoc]
  apply BatchCells.bound test cs bs coins good
  intro C
  obtain ⟨l,sub,le⟩ := run C
  exact Nat.le_trans le (cost xs full da db q same j V contains l sub)

inductive Event where
  | run
  | mark
  | reset (height : Nat)

open Event

/-- Number of marks before the next restart. -/
def remaining : List Event → Nat
  | [] => 0
  | run :: t => remaining t
  | mark :: t => remaining t + 1
  | reset _ :: _ => 0

def byRun : List Event → Nat
  | [] => 0
  | run :: t => 4 * remaining t + byRun t
  | mark :: t => byRun t
  | reset h :: t => h + byRun t

def byMark : List Event → Nat → Nat
  | [], _ => 0
  | run :: t, j => byMark t (j+1)
  | mark :: t, j => 4*j + byMark t j
  | reset h :: t, _ => h + byMark t 0

theorem recount (es : List Event) (j : Nat) :
    byMark es j = byRun es + 4*j*remaining es := by
  induction es generalizing j with
  | nil => simp [byMark,byRun,remaining]
  | cons e es ih =>
    cases e <;> simp only [byMark,byRun,remaining,ih,Nat.mul_add,Nat.add_mul,
      Nat.mul_one,Nat.mul_zero,Nat.zero_mul] <;> omega

/-- Decide at each mark whether to pay for it or restart. The input
has a mark's height in a reset slot. -/
def optimum : List Event → Nat → Nat
  | [], _ => 0
  | run :: t, j => optimum t (j+1)
  | mark :: t, j => 4*j + optimum t j
  | reset h :: t, j => min (h + optimum t 0) (4*j + optimum t j)

def choose : List Event → Nat → List Event
  | [], _ => []
  | run :: t, j => run :: choose t (j+1)
  | mark :: t, j => mark :: choose t j
  | reset h :: t, j =>
      if h + optimum t 0 ≤ 4*j + optimum t j then reset h :: choose t 0
      else mark :: choose t j

theorem attained (es : List Event) (j : Nat) :
    byMark (choose es j) j = optimum es j := by
  induction es generalizing j with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp only [choose,optimum,byMark,ih]
    split <;> simp only [byMark,ih] <;> omega

inductive Plan : List Event → List Event → Prop
  | nil : Plan [] []
  | keep {e es out} : Plan es out → Plan (e::es) (e::out)
  | pay {h es out} : Plan es out → Plan (reset h::es) (mark::out)

theorem legal (es : List Event) (j : Nat) : Plan es (choose es j) := by
  induction es generalizing j with
  | nil => exact .nil
  | cons e es ih =>
    cases e <;> simp only [choose]
    · exact .keep (ih _)
    · exact .keep (ih _)
    split
    · exact .keep (ih _)
    exact .pay (ih _)

theorem best {es out : List Event} (h : Plan es out) :
    byRun (choose es 0) ≤ byRun out := by
  suffices ∀ j, optimum es j ≤ byMark out j by
    have a := this 0
    rw [← attained,recount,recount] at a
    simpa using a
  induction h with
  | nil => intro j; exact Nat.le_refl _
  | @keep e es out h ih =>
    intro j
    have := ih j
    have := ih 0
    have := ih (j+1)
    cases e <;> simp only [optimum,byMark] <;> omega
  | pay _ ih =>
    intro j
    have := ih j
    simp only [optimum,byMark]
    omega

end
end LinearMatroid.BatchSpan
