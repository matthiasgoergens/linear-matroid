import LinearMatroid.RestoreTest
import LinearMatroid.Freeze

/-! Charge failures after forcing some labels to failures before forcing.
The list is expensive first. -/
namespace LinearMatroid.LateSupport
open Classical LocalOrder Freeze RestoreTest
noncomputable section
variable {α : Type}

def miss (L : Mask α) (p : α → List α → Prop) :=
  tally (fun x t => L x ∧ ¬ p x t)

private theorem bill (M : Rank α) (A F W : Mask α) (xs : List α)
    (sep : ∀ x, W x → ¬ F x)
    (fail : ∀ x t, (∃ l, xs = l ++ x::t) → W x →
      ¬ pick M (join A F) allItems x t) :
    sizeOfMask W xs + sizeOfMask F xs + tally (pick M (join A F) allItems) xs ≤
    miss (join F W) (pick M A allItems) xs + tally (pick M A allItems) xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have prev := ih (fun y u ⟨l,h⟩ => fail y u ⟨x::l,by simp [h]⟩)
    have no := fail x t ⟨[],rfl⟩
    have sub (p : pick M (join A F) allItems x t) : pick M A allItems x t :=
      ⟨trivial,Rank.smaller (fun _ h => h.imp_left Or.inl) p.2⟩
    have gone (h : F x) : ¬ pick M (join A F) allItems x t := by
      intro p
      have e : add x (pool (join A F) allItems t) = pool (join A F) allItems t := by
        funext y; simp only [add,pool,join]; grind
      have := p.2
      rw [e] at this
      omega
    simp only [sizeOfMask,miss,tally,join] at *
    grind

theorem charge (M : Rank α) (A F W : Mask α) (xs : List α)
    (present : ∀ x, F x → x ∈ xs)
    (sep : ∀ x, W x → ¬ F x)
    (fail : ∀ x t, (∃ l, xs = l ++ x::t) → W x →
      ¬ pick M (join A F) allItems x t) :
    sizeOfMask W xs ≤ miss (join F W) (pick M A allItems) xs := by
  have a := bill M A F W xs sep fail
  have b := total M A allItems xs
  have c := total M (join A F) allItems xs
  have d := total M A F xs
  have cap (ys : List α) : tally (pick M A F) ys ≤ sizeOfMask F ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have p : pick M A F x t → F x := fun h => h.1
      simp only [tally,sizeOfMask] at *
      grind
  rw [show pool (join A F) allItems xs = pool A allItems xs by
    funext x; have := present x; simp only [pool,join,seen,allItems]; grind] at c
  rw [show pool A F xs = join A F by
    funext x; have := present x; simp only [pool,join,seen]; grind] at d
  have := cap xs
  omega

/-- The support of a promoted label spans its target in the forced scan.
Only the other support members and the promoted label are needed. -/
theorem test (M : Rank α) (A B F W : Mask α) (xs : List α)
    (present : ∀ x, F x → x ∈ xs)
    (sep : ∀ x, W x → ¬ F x)
    (support : ∀ x t, (∃ l, xs = l ++ x::t) → W x → ∃ D : Mask α,
      M.r (add x D) ≤ M.r D ∧ Sub D (pool (join A F) allItems t)) :
    sizeOfMask W xs ≤ miss (join F W) (pick M B allItems) xs +
      PairBudget.diff M B A xs := by
  have fail (x : α) (t : List α) (mem : ∃ l, xs = l ++ x::t) (h : W x) :
      ¬ pick M (join A F) allItems x t := by
    obtain ⟨D,span,sub⟩ := support x t mem h
    exact fun p => Nat.not_lt_of_ge span (Rank.smaller sub p.2)
  refine Nat.le_trans (charge M A F W xs present sep fail) ?_
  clear fail support present
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    simp only [miss,PairBudget.diff,tally] at *
    grind

private theorem two (a b : Nat) : 2*a*b ≤ a*a+b*b := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : a*a+(a+z)*(a+z) = 2*a*(a+z)+z*z := by grind
    omega
  · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : (b+z)*(b+z)+b*b = 2*(b+z)*b+z*z := by grind
    omega

def squares (ns : List Nat) := (ns.map (fun n => n*n)).sum

private theorem cross (a : Nat) (ns : List Nat) :
    2*a*ns.sum ≤ ns.length*(a*a) + squares ns := by
  induction ns with
  | nil => simp [squares]
  | cons b ns ih =>
    rw [List.sum_cons,Nat.mul_add,List.length_cons,Nat.add_mul,Nat.one_mul]
    have := two a b
    simp only [squares,List.map_cons,List.sum_cons] at *
    omega

theorem average (ns : List Nat) : ns.sum * ns.sum ≤ ns.length * squares ns := by
  induction ns with
  | nil => simp
  | cons a ns ih =>
    have h := cross a ns
    rw [List.sum_cons,List.length_cons,show squares (a::ns) = a*a+squares ns by simp [squares],
      Nat.add_mul ns.length, Nat.one_mul,Nat.mul_add ns.length,
      show (a+ns.sum)*(a+ns.sum) = a*a+2*a*ns.sum+ns.sum*ns.sum by grind]
    omega

/-- Batch sizes are closed neighbourhood sizes when peeling a vertex of
minimum degree from the conflict graph. Each batch of size s removes
at least s(s-1)/2 edges. -/
theorem density (ns : List Nat) (k e : Nat) (tests : ns.length ≤ k)
    (budget : squares ns ≤ ns.sum + 2*e) :
    ns.sum * ns.sum ≤ k * (ns.sum + 2*e) :=
  Nat.le_trans (average ns) (Nat.mul_le_mul tests budget)

end
end LinearMatroid.LateSupport
