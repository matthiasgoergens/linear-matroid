import LinearMatroid.TwoCompileRange
import LinearMatroid.TwoDual

/-! Endpoint ranks of a quota tree and the intervening Higgs lifts. -/
namespace LinearMatroid.QuotaLift
open Offline TwoExchange TwoCompile

theorem dual_meld (s t : Two.Tree) :
    Two.dual (.join s t) = .join (Two.dual s) (Two.dual t) := rfl

def indicator (X : Test) : Weight := fun x => if X x then 1 else 0
def outside (X : Test) := cheap (indicator X) 1
def accepted (s : Tree) (X : Test) := (Two.eval (outside X) (compile s)).accepted
def pending (s : Tree) (X : Test) := (Two.eval (outside X) (compile s)).live

/-- Total chosen minus the number outside X that must be taken. -/
def rankAt (s : Tree) (k : Nat) (X : Test) :=
  k - (accepted s X + (pending s X - (upper s - k)))

variable {s : Tree} {k : Nat} {X : Test}

private theorem count (b : Bag) (X : Test) :
    cnt (indicator X) 1 b + b.countP X = b.length := by
  induction b with
  | nil => simp [cnt,Sync.low]
  | cons x b ih =>
    simp only [cnt,List.map_cons,Sync.low_cons,List.countP_cons,List.length_cons] at *
    cases h : X x <;> simp [indicator,h] at * <;> omega

theorem rank_spec (f : ∃ b, Basis s k b) (X : Test) :
    (∃ b, Basis s k b ∧ b.countP X = rankAt s k X) ∧
    ∀ b, Basis s k b → b.countP X ≤ rankAt s k X := by
  obtain ⟨b,h,e⟩ := f
  have ⟨lo,hi⟩ := bounds h
  have g : Fits (.quota k k s) b := ⟨h,by omega⟩
  obtain ⟨a,l,d,r⟩ := frontier g (indicator X)
  have ha := r.mandatory
  have hu := r.possible
  simp only [lower,upper] at ha hu
  have nil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst l
  have fit : Fits (.quota k k s) a := by simpa using r.free [] (.refl _)
  have val := congrArg TwoEndpoints.Counts.accepted (r.evaluation 1)
  simp only [compile,Two.eval,Two.act,List.length_nil,List.countP_nil,Nat.add_zero] at val
  have sz : (Two.eval (outside X) (compile s)).size = upper s - lower s := by
    obtain ⟨a',l',_,q⟩ := frontier h (indicator X)
    have := q.mandatory
    have := q.possible
    rw [outside,q.evaluation]
    simp only
    omega
  have key : a.countP X = rankAt s k X := by
    have := count a X
    simp only [rankAt,accepted,pending,outside] at *
    omega
  refine ⟨⟨a,⟨fit.1,by omega⟩,key⟩,?_⟩
  intro y hy
  have z := (r.comparison y ⟨hy.1,by have := hy.2; omega⟩ 1).1
  have := count a X
  have := count y X
  have := hy.2
  omega

private theorem limits (ok : viable s = true) (X : Test) :
    accepted s X ≤ lower s ∧ pending s X + lower s ≤ upper s := by
  obtain ⟨b,h,_⟩ := (feasible_iff s _).mpr ⟨ok,Nat.le_refl _,range ok⟩
  obtain ⟨a,l,_,r⟩ := frontier h (indicator X)
  have := cnt_le (indicator X) 1 a
  have := cnt_le (indicator X) 1 l
  have := r.mandatory
  have := r.possible
  simp only [accepted,pending,outside,r.evaluation]
  omega

theorem higgs (ok : viable s = true) (lo : lower s ≤ k) (hi : k ≤ upper s)
    (X : Test) :
    rankAt s k X = min (rankAt s (upper s) X)
      (rankAt s (lower s) X + (k - lower s)) := by
  have := limits ok X
  unfold rankAt
  omega

theorem meld (a b : Tree) (ha : viable a = true) (hb : viable b = true) (X : Test) :
    rankAt (.join a b) (lower a + lower b) X =
      rankAt a (lower a) X + rankAt b (lower b) X ∧
    rankAt (.join a b) (upper a + upper b) X =
      rankAt a (upper a) X + rankAt b (upper b) X := by
  have := limits ha X
  have := limits hb X
  simp only [rankAt,upper,accepted,pending,compile,Two.eval,Two.plus] at *
  omega

private theorem pending_anti {X Y : Test} (sub : ∀ x, X x = true → Y x = true)
    (t : Two.Tree) :
    (Two.eval (outside Y) t).live ≤ (Two.eval (outside X) t).live := by
  have c (xs : IDs) : xs.countP (outside Y) ≤ xs.countP (outside X) := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      have := sub x
      rw [List.countP_cons,List.countP_cons]
      have b : outside Y x = true → outside X x = true := by
        cases hx : X x <;> cases hy : Y x <;> simp_all [outside,cheap,indicator]
      split <;> split <;> first | omega | contradiction | solve_by_elim
  induction t with
  | nil => exact Nat.le_refl _
  | join a b ha hb => exact Nat.add_le_add ha hb
  | batch a xs k j ih =>
    simp only [Two.eval,Two.act,Two.size_eq]
    have := c xs
    omega

/-- Quotient criterion in rank form, for any two feasible layers. -/
theorem quotient {i j : Nat} (ok : viable s = true)
    (lo : lower s ≤ i) (ij : i ≤ j) (hi : j ≤ upper s)
    {X Y : Test} (sub : ∀ x, X x = true → Y x = true) :
    rankAt s i Y + rankAt s j X ≤ rankAt s j Y + rankAt s i X := by
  have := limits ok X
  have := limits ok Y
  have q : pending s Y ≤ pending s X := pending_anti sub (compile s)
  unfold rankAt
  omega

end LinearMatroid.QuotaLift
