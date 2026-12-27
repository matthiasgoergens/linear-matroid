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

theorem slots (xs : List α) (full : ∀ z, z ∈ xs) (start : Ext p (earlier a)) :
    ∃ t k : α → Nat, earlier t = earlier a ∧ (∀ x, k x ≤ t x) ∧
      (∀ S, Ext p (earlier (mix t k S))) ∧
      ∀ S x, ¬S x → ∀ z, earlier (mix t k S) z x ↔ offer p (before a x) S x z := by
  let n := (xs.map a).sum + 1
  have lim (x : α) : a x < n := by
    have aux (l : List α) (m : x ∈ l) : a x ≤ (l.map a).sum := by
      induction l with
      | nil => simp at m
      | cons y l ih =>
        simp only [List.map_cons,List.sum_cons]
        rcases List.mem_cons.mp m with rfl|h
        · omega
        · have := ih h; omega
    exact Nat.lt_succ_of_le (aux xs (full x))
  let r := fun x => 2*a x+1
  let g := fun x => BatchDistance.push p (fun _ => 0) (fun y => r y+1) x xs
  let key := fun (i : Nat) x => i*n + a x
  have cmp (i j : Nat) (x y : α) :
      key i x < key j y ↔ i < j ∨ (i = j ∧ a x < a y) := by
    have l : i < j → key i x < key j y := fun h => BatchDistance.lex h (lim x)
    have h : j < i → key j y < key i x := fun h => BatchDistance.lex h (lim y)
    by_cases e : i = j
    · subst j; simp [key]
    omega
  have info := fun x => BatchDistance.spec p (fun _ => 0) (fun y => r y+1) x xs
  have old : ∀ x y, p x y → a x < a y := fun _ _ h => start.keep h
  have low (x) : g x < r x := by
    rcases (info x).2.2 with e|⟨y,h,e⟩
    · change g x = 0 at e
      unfold r; omega
    change g x = r y+1 at e
    have := old y x h
    unfold r at *; omega
  let t := fun x => key (r x) x
  let k := fun x => key (g x) x
  have dec (x) : k x ≤ t x := Nat.le_of_lt ((cmp _ _ x x).mpr (.inl (low x)))
  refine ⟨t,k,?_,dec,?_,?_⟩
  · funext x y; apply propext
    change key (r x) x < key (r y) y ↔ a x < a y
    rw [cmp]; unfold r; omega
  · intro S
    let f := fun x => if S x then g x else r x
    have eq (x) : mix t k S x = key (f x) x := by unfold mix f; split <;> rfl
    refine ⟨⟨fun _ => Nat.lt_irrefl _,fun h l => Nat.lt_trans h l⟩,?_,?_⟩
    · intro x y ne
      have v : a x < a y ∨ a y < a x := start.tot x y ne
      unfold earlier
      rw [eq,eq,cmp,cmp]; omega
    · intro x y h
      have m : r x+1 ≤ g y := (info y).2.1 x (full x) h
      have := low x
      have := low y
      unfold earlier
      rw [eq,eq,cmp]
      left; unfold f; split <;> split <;> omega
  intro S x nx z
  unfold earlier mix
  rw [ite_eq_right nx]
  by_cases h : a z < a x
  · have l : t z < t x := (cmp _ _ z x).mpr (.inl (by unfold r; omega))
    have := dec z
    exact iff_of_true (by split <;> omega) (.inl h)
  have tie : ¬t z < t x := by unfold t; rw [cmp]; unfold r; omega
  constructor
  · intro l
    split at l
    · rename_i sz
      have ne : z ≠ x := by rintro rfl; contradiction
      have u := (cmp _ _ z x).mp l
      refine .inr ⟨ne,⟨h,?_⟩,sz⟩
      intro y yz
      have m : r y+1 ≤ g z := (info z).2.1 y (full y) yz
      unfold before; unfold r at *; omega
    contradiction
  rintro (l|⟨_,v,s⟩)
  · exact (h l).elim
  rw [ite_eq_left s]
  apply (cmp _ _ z x).mpr
  left
  rcases (info z).2.2 with e|⟨y,j,e⟩
  · change g z = 0 at e
    unfold r; omega
  have m : a y < a x := v.2 y j
  change g z = r y+1 at e
  unfold r at *; omega

/-- Move S immediately after the last old prerequisite, retaining the
old order outside S. The tie order is the old linear extension. -/
theorem advance (xs : List α) (full : ∀ x, x ∈ xs)
    (start : Ext p (earlier a)) (S : Mask α) :
    ∃ u, Ext p u ∧ ∀ x, ¬S x → ∀ z, u z x ↔ offer p (before a x) S x z := by
  obtain ⟨t,k,_,_,ok,view⟩ := slots xs full start
  exact ⟨_,ok S,view S⟩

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
