import LinearMatroid.SeriesShield
import LinearMatroid.MajorityCore

/-! The price of arbitrary shields in a series extension is the cost
of a temporary contraction plus a list of possible winners. -/
namespace LinearMatroid.ShieldMargin
open Classical SeriesShield Freeze LocalOrder
open ContextSuspend (skip seed)
noncomputable section
variable {α : Type}

def pred (P : α → α → Prop) (i : α) : Mask α := fun j => P j i

def core (M : Rank α) (P : α → α → Prop) (C U : Mask α) :=
  ∀ i, ¬ U i → skip M (pred P) C i

def single (W : Mask (Pair α)) : Mask α := fun i => W (i,true) ∧ ¬ W (i,false)
def pack (C U : Mask α) : Mask (Pair α) := fun p => C p.1 ∨ copies U p

variable (c : Count α) (M : Rank α) (P : α → α → Prop)

theorem unpack {W : Mask (Pair α)}
    (safe : SpanDelay.shields (series c M) W marked (before P)) :
    core M P (both W) (single W) := by
  intro i out
  by_cases d : both W i
  · exact seed M _ _ _ d
  have a : ¬ W (i,true) := by unfold both single at *; grind
  let S := join W (before P (i,true))
  have x : ¬ S (i,true) := by simp [S,join,before,a]
  have y : S (i,!true) := by simp [S,join,before]
  have h : val c M (add (i,true) S) ≤ val c M S := safe (i,true) rfl
  rw [delta,ite_eq_right x,ite_eq_left y] at h
  have sub : Sub (both S) (join (both W) (pred P i)) := by
    intro j
    simp [both,S,join,before,pred]
    grind
  apply Nat.le_of_not_gt
  intro inc
  have := Rank.smaller sub inc
  omega

variable (xs : List α) (full : ∀ i, i ∈ xs)
include full

private theorem cardRank (A : Mask α) : M.r A ≤ sizeOfMask A xs := by
  have t := greedy_rank M A xs
  rw [show seen A xs = A by funext i; simp [seen,full]] at t
  rw [← t]
  clear t full
  unfold sizeOfMask
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    simp only [tally]
    have : takeItem M A i l → A i := fun h => h.1
    by_cases a : A i <;> by_cases b : takeItem M A i l <;> simp [a,b] at * <;> omega

theorem price (W : Mask (Pair α)) (cnt : ∀ A, c.c A = sizeOfMask A xs) :
    2 * M.r (both W) + c.c (single W) ≤ (series c M).r W := by
  have le : sizeOfMask (both W) xs + sizeOfMask (single W) xs ≤ sizeOfMask (supp W) xs := by
    clear cnt full
    unfold sizeOfMask
    induction xs with
    | nil => exact Nat.le_refl _
    | cons i l ih =>
      simp only [tally]
      unfold both single supp at *
      grind
  change _ ≤ val c M W
  unfold val
  rw [cnt,cnt]
  have := cardRank M xs full (both W)
  omega

private theorem sameSpan {A B : Mask α} (sub : Sub A B)
    (eq : M.r A = M.r B) (D : Mask α) :
    M.r (join A D) = M.r (join B D) := by
  have t := total M A D xs
  have v := total M B D xs
  have poolEq (Y D : Mask α) : pool Y D xs = join Y D := by funext i; simp [pool,seen,join,full]
  rw [poolEq] at t v
  have low := total M (join A D) (join B D) xs
  rw [poolEq,show join (join A D) (join B D) = join B D by
    funext i; simp only [join]; have := sub i; grind] at low
  have high : tally (pick M B D) xs ≤ tally (pick M A D) xs := by
    clear t v low full poolEq
    induction xs with
    | nil => exact Nat.le_refl _
    | cons i l ih =>
      have : pick M B D i l → pick M A D i l :=
        fun h => ⟨h.1,Rank.smaller (fun j w => Or.imp_left (sub j) w) h.2⟩
      simp only [tally]
      grind
  omega

private theorem basis (C : Mask α) :
    ∃ I, Sub I C ∧ M.r I = M.r C ∧ c.c I = M.r C := by
  suffices ∀ l : List α, ∃ I, Sub I (seen C l) ∧ M.r I = M.r (seen C l) ∧
      c.c I = M.r (seen C l) by
    simpa only [show seen C xs = C by funext i; simp [seen,full]] using this xs
  intro l
  induction l with
  | nil =>
    rw [show seen C [] = fun _ => False by funext i; simp [seen]]
    exact ⟨_,fun _ h => h,rfl,c.zero.trans M.zero.symm⟩
  | cons i t ih =>
    by_cases a : C i
    · rw [show seen C (i::t) = add i (seen C t) by funext j; simp [seen,add]; grind]
      obtain ⟨I,s,e,k⟩ := ih
      have step := M.step i (seen C t)
      by_cases up : M.r (seen C t) < M.r (add i (seen C t))
      · have win := Rank.smaller s up
        have no : ¬ I i := by
          intro b
          rw [show add i I = I by funext j; simp [add]; grind] at win
          omega
        have := M.step i I
        exact ⟨add i I,fun j h => Or.imp_right (s j) h,by omega,by rw [c.step i I no]; omega⟩
      · exact ⟨I,fun j h => Or.inr (s j h),by omega,by omega⟩
    · rwa [show seen C (i::t) = seen C t by funext j; simp [seen]; grind]

private theorem prune {C U : Mask α} (cover : core M P C U)
    (wf : WellFounded P) (tr : ∀ {i j k}, P i j → P j k → P i k) :
    ∀ i, ¬ U i → skip M (fun x y => U y ∧ P y x) C i := by
  intro i
  induction i using wf.induction with
  | h i ih =>
    intro out
    let A := join C (fun j => U j ∧ P j i)
    let B := join C (pred P i)
    have zero (ts : List α) : tally (pick M A (pred P i)) ts = 0 := by
      induction ts with
      | nil => rfl
      | cons j l h =>
        have no : ¬ pick M A (pred P i) j l := by
          intro win
          have ji : P j i := win.1
          have inc : M.r A < M.r (add j A) := Rank.smaller (fun _ e => .inl e) win.2
          by_cases u : U j
          · have y : A j := .inr ⟨u,ji⟩
            rw [show add j A = A by funext z; simp [add]; grind] at inc
            omega
          apply Nat.not_lt_of_ge (ih j ji u)
          exact Rank.smaller (fun _ e => Or.imp_right (fun q => ⟨q.1,tr q.2 ji⟩) e) inc
        simp [tally,no,h]
    have eq := total M A (pred P i) xs
    rw [zero,Nat.add_zero,show pool A (pred P i) xs = B by
      funext j; simp [pool,A,B,join,seen,pred,full]; grind] at eq
    have s : Sub A B := fun j h => Or.imp_right And.right h
    have m := sameSpan M xs full s eq (fun j => j = i)
    rw [show join A (fun j => j = i) = add i A by funext j; simp [join,add,or_comm],
        show join B (fun j => j = i) = add i B by funext j; simp [join,add,or_comm]] at m
    change M.r (add i A) ≤ M.r A
    rw [m,eq]
    exact cover i out

theorem build {C U : Mask α} (cover : core M P C U)
    (wf : WellFounded P) (tr : ∀ {i j k}, P i j → P j k → P i k)
    (cnt : ∀ A, c.c A = sizeOfMask A xs) :
    ∃ W, SpanDelay.shields (series c M) W marked (before P) ∧
      (series c M).r W ≤ 2 * M.r C + c.c U := by
  obtain ⟨I,s,e,b⟩ := basis c M xs full C
  have small : core M P I U := by
    intro i out
    have h := cover i out
    unfold skip at h ⊢
    rw [← show join I (add i (pred P i)) = add i (join I (pred P i)) by
          funext j; simp [join,add]; grind,
        sameSpan M xs full s e, sameSpan M xs full s e,
        show join C (add i (pred P i)) = add i (join C (pred P i)) by
          funext j; simp [join,add]; grind]
    exact h
  refine ⟨pack I U,?_,?_⟩
  · rintro ⟨i,b'⟩ mark
    have : b' = true := mark
    subst b'
    let S := join (pack I U) (before P (i,true))
    change val c M (add (i,true) S) ≤ val c M S
    rw [delta]
    by_cases a : S (i,true)
    · simp [a]
    have no : ¬ U i := by simp [S,join,pack,copies,marked,before] at a; exact a.2
    have y : S (i,!true) := by simp [S,join,before]
    have inc : M.r (add i (both S)) ≤ M.r (both S) := by
      apply Nat.le_of_not_gt; intro up
      apply Nat.not_lt_of_ge (prune M P xs full small wf tr i no)
      apply Rank.smaller _ up
      intro j
      simp [both,S,join,pack,copies,marked,before]; grind
    rw [ite_eq_right a,ite_eq_left y]
    omega
  · change val c M (pack I U) ≤ _
    unfold val
    rw [show both (pack I U) = I by funext i; simp [both,pack,copies,marked]; grind,e]
    have le : c.c (supp (pack I U)) ≤ c.c I + c.c U := by
      rw [cnt,cnt,cnt]
      clear cnt full
      unfold sizeOfMask
      induction xs with
      | nil => exact Nat.le_refl _
      | cons i l ih =>
        simp only [tally]
        have : supp (pack I U) i → I i ∨ U i := by simp [supp,pack,copies,marked]
        grind
    omega

theorem equivalence (wf : WellFounded P) (tr : ∀ {i j k}, P i j → P j k → P i k)
    (cnt : ∀ A, c.c A = sizeOfMask A xs) (k : Nat) :
    (∃ W, SpanDelay.shields (series c M) W marked (before P) ∧ (series c M).r W ≤ k) ↔
    ∃ C U, core M P C U ∧ 2 * M.r C + c.c U ≤ k := by
  constructor
  · rintro ⟨W,h,l⟩
    exact ⟨_,_,unpack c M P h,Nat.le_trans (price c M xs full W cnt) l⟩
  · rintro ⟨C,U,h,l⟩
    obtain ⟨W,s,a⟩ := build c M P xs full h wf tr cnt
    exact ⟨W,s,Nat.le_trans a l⟩

end
end LinearMatroid.ShieldMargin
