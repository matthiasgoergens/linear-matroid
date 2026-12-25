import LinearMatroid.ChainSandwich

/-! Certifying blocks without knowing their internal order during probing. -/
namespace LinearMatroid.BlockSandwich
open Classical
noncomputable section
variable {α : Type}

/-- A strict interval straddles at least one boundary of every slot it contains.
Slots are one-based. A boundary i asks whether the slot is greater than i. -/
theorem boundary {l h j : Nat} (p : 0 < l) (a : l ≤ j) (z : j ≤ h) :
    l = h ∨ ChainProbe.flip (l-1) (h-1) (j-1) ∨ ChainProbe.flip (l-1) (h-1) j := by
  unfold ChainProbe.flip
  omega

/-- B is optimal in the late completion, T the block labels lost early.
At fixed within-block orders these are the only undecided memberships on C. -/
theorem width (M : Rank α) (B T C : Mask α) (support : α → Mask α)
    (ins : ∀ x b, support x b → B b)
    (span : ∀ x, M.r (add x (support x)) ≤ M.r (support x))
    (xs : List α) (full : ∀ x, x ∈ xs)
    (basis : M.r (SharedSample.frozen B T) + sizeOfMask (fun y => B y ∧ T y) xs =
      M.r allItems)
    (lost : ∀ x t, (∃ l, xs = l ++ x::t) → T x → B x ∧ ¬takeItem M allItems x t)
    (lo hi block forecast : α → Nat)
    (pos : ∀ x, 0 < lo x)
    (inside : ∀ x, T x → C x)
    (internal : ∀ x t, (∃ l, xs = l ++ x::t) → ¬ B x → C x →
      ∀ b, C b → support x b → b ∈ t)
    (early : ∀ x t, (∃ l, xs = l ++ x::t) → ¬ C x →
      ∀ b, C b → b ∉ t → lo x ≤ block b)
    (last : ∀ x, ¬ B x → ¬ C x → ∀ b, C b → support x b →
      block b ≤ forecast x ∧ forecast x ≤ hi x) :
    sizeOfMask T xs ≤
      sizeOfMask (fun x => ¬ C x ∧ lo x = hi x) xs +
      sizeOfMask (fun x => ¬ C x ∧ lo x < hi x ∧
        lo x ≤ forecast x ∧ forecast x ≤ hi x) xs := by
  have h := ChainSandwich.uncertainty M B T C support ins span xs full basis lost
    (fun x => lo x - 1) hi block forecast inside internal
    (fun x t e c b d m => by have := early x t e c b d m; have := pos x; omega) last
  refine Nat.le_trans h ?_
  clear h full basis lost internal early
  unfold sizeOfMask
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have := pos x
    simp only [tally]
    grind

/-- Each pass that continues absorbs more than n/b labels. -/
theorem passes {b n u : Nat} (pins : List Nat) (h : ∀ p ∈ pins, n < b*p)
    (total : pins.sum ≤ u) (sub : u ≤ n) (pos : 0 < b) :
    pins.length + 1 ≤ b := by
  cases pins with
  | nil => exact pos
  | cons p ps =>
    have aux (l : List Nat) (e : ∀ q ∈ l, n < b*q) : l.length*n ≤ b*l.sum := by
      induction l with
      | nil => simp
      | cons q l ih =>
        have := e q (by simp)
        specialize ih (fun a m => e a (by simp [m]))
        rw [List.length_cons,List.sum_cons,Nat.add_mul,Nat.one_mul,Nat.mul_add]
        omega
    have := aux ps (fun a m => h a (by simp [m]))
    have := h p (by simp)
    have cap := Nat.mul_le_mul_left b (Nat.le_trans total sub)
    rw [List.sum_cons,Nat.mul_add] at cap
    rw [List.length_cons]
    apply Classical.byContradiction
    intro he
    have := Nat.mul_le_mul_right n (show b ≤ ps.length+1 by omega)
    rw [Nat.add_mul,Nat.one_mul] at this
    omega

end
end LinearMatroid.BlockSandwich

namespace LinearMatroid.BlockSandwich

/-- Each row spends b median steps. Its surviving mass is multiplied
by 1+2^b. Track the weight of any one basis through the pass. -/
inductive Pass (b : Nat) : Nat → Nat → Nat → Nat → Prop
  | done (mass weight : Nat) (le : weight ≤ mass) : Pass b mass weight 0 0
  | row {mass weight live rows misses : Nat} (hit : Bool)
      (small : 2^b * live ≤ mass)
      (rest : Pass b (mass + 2^b * live) (if hit then weight + 2^b * weight else weight)
        rows misses) :
      Pass b mass weight (rows+1) (if hit then misses+1 else misses)

theorem growth {b m w u d : Nat} (tr : Pass b m w u d) :
    (2^b)^d * w ≤ 2^u * m := by
  induction tr with
  | done m w le => simpa
  | @row m w l r d hit small rest ih =>
    rw [Nat.pow_succ,Nat.mul_assoc]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ (show m + 2^b*l ≤ 2*m by omega))
    refine Nat.le_trans ?_ ih
    cases hit
    · exact Nat.le_refl _
    · simp only [ite_true,Nat.pow_succ,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)

theorem finalBound {b n m u d pins width : Nat}
    (tr : Pass b m 1 u d) (menu : m ≤ 2^n) (sub : u ≤ n)
    (stop : b*pins ≤ n) (charge : width ≤ pins + d) :
    b*width ≤ 3*n := by
  have e : b*d ≤ u+n := by
    apply HiddenChain.ticket
    have g := growth tr
    rw [Nat.mul_one] at g
    exact Nat.le_trans g (Nat.mul_le_mul_left _ menu)
  have h := Nat.mul_le_mul_left b charge
  rw [Nat.mul_add] at h
  omega

end LinearMatroid.BlockSandwich

namespace LinearMatroid.BlockSandwich

/-- A block gives its original size and its absorbed outsider count.
Skip local solves if arrivals exceed b times the original size. -/
def skipped (b : Nat) (p : Nat × Nat) :=
  if b*p.1 < p.2 then p.1 else 0

def localSize (b : Nat) (p : Nat × Nat) :=
  if b*p.1 < p.2 then 0 else p.1+p.2

theorem skipCharge (b : Nat) (blocks : List (Nat × Nat)) :
    b*(blocks.map (skipped b)).sum ≤ (blocks.map Prod.snd).sum ∧
    ∀ p ∈ blocks, localSize b p ≤ (b+1)*p.1 := by
  induction blocks with
  | nil => simp
  | cons p ps ih =>
    constructor
    · simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      apply Nat.add_le_add _ ih.1
      unfold skipped
      split
      · omega
      · simp
    · intro q m
      rcases List.mem_cons.mp m with e|h
      · rw [Nat.add_mul,Nat.one_mul]
        unfold localSize
        split <;> omega
      · exact ih.2 q h

theorem residual {n b u width omitted left : Nat}
    (charge : b*omitted ≤ u) (gap : b*width ≤ 3*n)
    (keep : left ≤ u + omitted + width) :
    b*left ≤ (b+1)*u + 3*n := by
  have := Nat.mul_le_mul_left b keep
  rw [Nat.mul_add,Nat.mul_add] at this
  rw [Nat.add_mul,Nat.one_mul]
  omega

end LinearMatroid.BlockSandwich
