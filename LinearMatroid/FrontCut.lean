import LinearMatroid.CutDecoding

/-! Test a cut by one rank query at the current ideal, without
knowing which labels actually move or which winners are displaced. -/
namespace LinearMatroid.FrontCut
open ChainRange RangeUnion AnchorRounds CutDecoding SwapComponents Classical
noncomputable section
variable {α : Type} {p : Rel α} {a b : α → Nat} {M : Rank α}

def before (a : α → Nat) (x : α) : Mask α := fun z => a z < a x

def offer (p : Rel α) (I S : Mask α) (x : α) : Mask α :=
  fun z => I z ∨ (z ≠ x ∧ avail p I z ∧ S z)

def test (M : Rank α) (p : Rel α) (I : Mask α) (x : α) (S : Mask α) :=
  M.r (add x (offer p I S x)) ≤ M.r (offer p I S x)

def flag (M : Rank α) (p : Rel α) (a : α → Nat) (S : Mask α) (x : α) :=
  ChainRange.win M (earlier a) x ∧ test M p (before a x) x S

/-- Every label crossing x has all original prerequisites before x.
Here x need not be outside S. -/
theorem covers (ok : ∀ T, Ext p (earlier (mix a b T))) (S : Mask α)
    (x : α) (d : dropBit M a b S x) : flag M p a S x := by
  have nx : ¬gain M a b x := fun h => h.1 d.1
  refine ⟨d.1,Nat.le_of_not_gt (fun e => d.2 (Rank.smaller ?_ e))⟩
  intro y h
  by_cases v : a y < a x
  · exact .inl v
  have ne : y ≠ x := by rintro rfl; exact Nat.lt_irrefl _ h
  simp only [earlier,slot,mix,nx,false_and,ite_false] at h
  split at h
  · rename_i m
    refine .inr ⟨ne,⟨v,?_⟩,m.2⟩
    intro z t
    have n : z ≠ y := by
      rintro rfl
      exact (ok S).irr _ ((ok S).keep t)
    have r := (ok (fun w => w = y)).keep t
    simp only [earlier,mix,ite_eq_right n,ite_true] at r
    exact Nat.lt_trans r h
  · contradiction

/-- Move S immediately after the last old prerequisite, retaining the
old order outside S. The tie order is the old linear extension. -/
theorem advance (xs : List α) (full : ∀ x, x ∈ xs)
    (start : Ext p (earlier a)) (S : Mask α) :
    ∃ u, Ext p u ∧ ∀ x, ¬S x → ∀ z, u z x ↔ offer p (before a x) S x z := by
  let t := fun x => 2 * a x + 1
  let k := fun y => BatchDistance.push p (fun _ => 0) (fun x => t x + 1) y xs
  let f := mix t k S
  have info := fun y => BatchDistance.spec p (fun _ => 0) (fun x => t x + 1) y xs
  have old : ∀ x y, p x y → a x < a y := fun _ _ h => start.keep h
  have le (x) : k x ≤ t x := by
    rcases (info x).2.2 with h|⟨y,r,h⟩
    · exact Nat.le_trans (Nat.le_of_eq h) (Nat.zero_le _)
    · have := old y x r
      change k x = t y + 1 at h
      unfold t at *
      omega
  have up (x) : f x ≤ t x := by unfold f mix; split; exact le x; exact Nat.le_refl _
  let u := fun x y => f x < f y ∨ (f x = f y ∧ a x < a y)
  refine ⟨u,⟨⟨?_,?_⟩,?_,?_⟩,?_⟩
  · intro x; unfold u; omega
  · intro x y z; unfold u; omega
  · intro x y ne
    have h : a x < a y ∨ a y < a x := start.tot x y ne
    unfold u; omega
  · intro x y r
    left
    apply Nat.lt_of_le_of_lt (up x)
    unfold f mix
    split
    · exact (info y).2.1 x (full x) r
    have := old x y r
    unfold t; omega
  intro x n z
  have fx : f x = t x := ite_eq_right n
  unfold u
  rw [fx]
  constructor
  · intro h
    by_cases e : a z < a x
    · exact .inl e
    have l : f z < t x := h.resolve_right (fun r => e r.2)
    have sz : S z := by
      apply Classical.byContradiction; intro s
      rw [show f z = t z from ite_eq_right s] at l
      unfold t at l; omega
    rw [show f z = k z from ite_eq_left sz] at l
    refine .inr ⟨fun eq => ?_,⟨e,?_⟩,sz⟩
    · subst z; contradiction
    intro y r
    have hy : t y + 1 ≤ k z := (info z).2.1 y (full y) r
    unfold before t at *
    omega
  · rintro (h|⟨_,av,sz⟩)
    · left
      apply Nat.lt_of_le_of_lt (up z)
      unfold before at h
      unfold t; omega
    left
    rw [show f z = k z from ite_eq_left sz]
    rcases (info z).2.2 with h|⟨y,r,h⟩
    · change k z = 0 at h
      unfold t; omega
    · have lt : a y < a x := av.2 y r
      change k z = t y + 1 at h
      unfold t at *
      omega

def leak (M : Rank α) (p : Rel α) (a : α → Nat) (S : Mask α) :=
  fun x => ¬S x ∧ flag M p a S x

def err (M : Rank α) (p : Rel α) (a b : α → Nat) (S : Mask α) :=
  fun x => victim M a b x ∧ ¬(S x ↔ test M p (before a x) x S)

theorem leaks (xs : List α) (nd : xs.Nodup) (full : ∀ x, x ∈ xs)
    (start : Ext p (earlier a)) (S : Mask α) (r : Nat)
    (budget : span M p xs S r) :
    sizeOfMask (leak M p a S) xs + sizeOfMask (leak M p a (off S)) xs ≤ r := by
  obtain ⟨u,eu,hu⟩ := advance xs full start S
  obtain ⟨v,ev,hv⟩ := advance xs full start (off S)
  have eq (T : Mask α) (w : Rel α)
      (h : ∀ x, ¬T x → ∀ z, w z x ↔ offer p (before a x) T x z)
      (x : α) (n : ¬T x) :
      ChainRange.win M w x ↔ ChainRange.win M (earlier a) x ∧ ¬flag M p a T x := by
    have e : (fun z => w z x) = offer p (before a x) T x := funext fun z => propext (h x n z)
    have sub : ChainRange.win M w x → ChainRange.win M (earlier a) x :=
      fun g => Rank.smaller (fun z l => (h x n z).mpr (.inl l)) g
    unfold flag test
    have d : ChainRange.win M w x ↔
        M.r (offer p (before a x) T x) < M.r (add x (offer p (before a x) T x)) := by
      unfold ChainRange.win; rw [e]
    grind
  have sum (l : List α) :
      sizeOfMask (leak M p a S) l + sizeOfMask (leak M p a (off S)) l +
      count M v S l + count M u allItems l =
      count M u S l + count M (earlier a) allItems l := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      have left := eq S u hu x
      have right := eq (off S) v hv x
      have fst : flag M p a S x → ChainRange.win M (earlier a) x := And.left
      have snd : flag M p a (off S) x → ChainRange.win M (earlier a) x := And.left
      simp only [count,sizeOfMask,tally,leak,allItems,off] at *
      grind
  have bill := sum xs
  rw [total M eu nd full,total M start nd full] at bill
  have := budget u v eu ev
  omega

theorem drops (early : ∀ x, b x ≤ a x) (ok : ∀ T, Ext p (earlier (mix a b T)))
    (xs : List α) (nd : xs.Nodup) (full : ∀ z, z ∈ xs) (S : Mask α) :
    sizeOfMask (dropBit M a b S) xs + sizeOfMask (dropBit M a b (off S)) xs =
      sizeOfMask (victim M a b) xs := by
  let w := fun T => earlier (slot M a b T)
  have all : ∀ T, Ext p (w T) := fun _ => ok _
  have start : Ext p (earlier a) := by
    have e : mix a b (fun _ => False) = a := by funext x; simp [mix]
    rw [← e]; exact ok _
  rw [volume early start (all allItems) xs nd full]
  suffices ∀ l, sizeOfMask (dropBit M a b S) l + sizeOfMask (dropBit M a b (off S)) l +
        count M (w S) allItems l + count M (w (off S)) allItems l =
      WitnessAnchors.gains M (earlier a) (earlier b) l + 2 * count M (earlier a) allItems l by
    have h := this xs
    rw [total M (all S) nd full,total M (all (off S)) nd full,total M start nd full] at h
    omega
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    have fst : dropBit M a b S x → ChainRange.win M (earlier a) x := And.left
    have snd : dropBit M a b (off S) x → ChainRange.win M (earlier a) x := And.left
    simp only [w,count,sizeOfMask,tally,WitnessAnchors.gains,allItems] at ih ⊢
    simp only [change early S x,change early (off S) x]
    unfold off gain at *
    grind

theorem cost (early : ∀ x, b x ≤ a x) (ok : ∀ T, Ext p (earlier (mix a b T)))
    (xs : List α) (nd : xs.Nodup) (full : ∀ z, z ∈ xs)
    (S : Mask α) (r : Nat) (budget : span M p xs S r) :
    sizeOfMask (err M p a b S) xs + sizeOfMask (err M p a b (off S)) xs ≤ 2*r := by
  have start : Ext p (earlier a) := by
    have e : mix a b (fun _ => False) = a := by funext x; simp [mix]
    rw [← e]; exact ok _
  have aux (l : List α) :
      sizeOfMask (err M p a b S) l + sizeOfMask (err M p a b (off S)) l +
        (sizeOfMask (dropBit M a b S) l + sizeOfMask (dropBit M a b (off S)) l) ≤
      sizeOfMask (victim M a b) l +
        2*(sizeOfMask (leak M p a S) l + sizeOfMask (leak M p a (off S)) l) := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons x l ih =>
      have h (T : Mask α) : dropBit M a b T x → victim M a b x ∧ flag M p a T x :=
        fun d => ⟨CutDecoding.mono early (fun _ _ => trivial) x d,covers ok T x d⟩
      have first := h S
      have second := h (off S)
      have old : victim M a b x → ChainRange.win M (earlier a) x := And.left
      simp only [sizeOfMask,tally,err,leak,flag,off] at ih first second ⊢
      grind
  have h := aux xs
  rw [drops early ok xs nd full S] at h
  have := leaks xs nd full start S r budget
  omega

def penalty (M : Rank α) (p : Rel α) (a : α → Nat) (cuts : List (Mask α)) (k : Nat)
    (x : α) : Nat :=
  if ChainRange.win M (earlier a) x then k - mistakes x (test M p (before a x) x) cuts else 0

def fees (M : Rank α) (p : Rel α) (a b : α → Nat) (xs : List α) : List (Mask α) → Nat
  | [] => 0
  | S::ss => sizeOfMask (err M p a b S) xs + sizeOfMask (err M p a b (off S)) xs +
      fees M p a b xs ss

theorem charge (xs : List α) (cuts : List (Mask α)) (k : Nat) :
    k * sizeOfMask (victim M a b) xs ≤
      fees M p a b xs cuts + (xs.map (penalty M p a cuts k)).sum := by
  induction xs with
  | nil => simp [sizeOfMask,tally]
  | cons x xs ih =>
    have row : fees M p a b (x::xs) cuts = fees M p a b xs cuts +
        (if victim M a b x then mistakes x (test M p (before a x) x) cuts else 0) := by
      clear ih
      induction cuts with
      | nil => simp [fees,mistakes]
      | cons S ss h =>
        simp only [fees,mistakes,sizeOfMask,tally,err] at h ⊢
        grind
    rw [row,List.map_cons,List.sum_cons,penalty]
    have old : victim M a b x → ChainRange.win M (earlier a) x := And.left
    simp only [sizeOfMask,tally,Nat.mul_add] at ih ⊢
    by_cases v : victim M a b x
    · simp only [v,old v,ite_true,Nat.mul_one]
      omega
    · simp only [v,ite_false,Nat.mul_zero]
      omega

/-- The allowance depends on the original order but not the moves.
The cuts can also be chosen separately for each original order. -/
theorem cap (xs : List α) (nd : xs.Nodup) (full : ∀ z, z ∈ xs) (D : Nat)
    (pay : ∀ a, Ext p (earlier a) →
      ∃ (cuts : List (Mask α)) (r : Mask α → Nat) (k : Nat),
      (∀ S ∈ cuts, span M p xs S (r S)) ∧ 0 < k ∧
      2*(cuts.map r).sum + (xs.map (penalty M p a cuts k)).sum ≤ k*D) :
    WitnessAnchors.cap M p xs D := by
  intro a b early ok
  have start : Ext p (earlier a) := by
    have e : mix a b (fun _ => False) = a := by funext x; simp [mix]
    rw [← e]; exact ok _
  obtain ⟨cuts,r,k,budget,pos,small⟩ := pay a start
  have endOrder : Ext p (earlier (slot M a b allItems)) := ok _
  rw [← volume early start endOrder xs nd full]
  have ub : fees M p a b xs cuts ≤ 2*(cuts.map r).sum := by
    clear small
    induction cuts with
    | nil => simp [fees]
    | cons S ss ih =>
      have h := cost early ok xs nd full S (r S) (budget S (by simp))
      have t := ih (fun T m => budget T (List.mem_cons_of_mem _ m))
      simp only [fees,List.map_cons,List.sum_cons]
      omega
  have lb := charge (M := M) (p := p) (a := a) (b := b) xs cuts k
  exact Nat.le_of_mul_le_mul_left (by omega : k * sizeOfMask (victim M a b) xs ≤ k*D) pos

end
end LinearMatroid.FrontCut
