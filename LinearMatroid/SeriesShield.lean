import LinearMatroid.SpanDelay

/-! Series pairs encode ordinary greedy in an unmarked-only shielding problem. -/
namespace LinearMatroid.SeriesShield
open Classical
noncomputable section
variable {α : Type}

structure Count (α : Type) where
  c : Mask α → Nat
  zero : c (fun _ => False) = 0
  step : ∀ x A, ¬ A x → c (add x A) = c A + 1

theorem countExists (xs : List α) (nd : xs.Nodup) (full : ∀ x, x ∈ xs) :
    ∃ c : Count α, c.c = fun A => sizeOfMask A xs := by
  refine ⟨⟨fun A => sizeOfMask A xs, ?_, ?_⟩, rfl⟩
  · suffices ∀ ys : List α, sizeOfMask (fun _ => False) ys = 0 from this xs
    intro ys
    unfold sizeOfMask
    induction ys <;> simp_all [tally]
  · intro x A no
    have h := full x
    clear full
    unfold sizeOfMask
    induction xs with
    | nil => simp at h
    | cons y ys ih =>
      obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
      by_cases eq : y = x
      · subst y
        have same : tally (fun z _ => add x A z) ys = tally (fun z _ => A z) ys := by
          clear ih h nd
          induction ys with
          | nil => rfl
          | cons z zs j =>
            simp at out
            simp only [tally,j (List.nodup_cons.mp nd).2 out.2]
            simp [add,Ne.symm out.1]
        simp only [tally,same]
        simp [add,no,Nat.add_comm]
      · have := ih nd ((List.mem_cons.mp h).resolve_left (Ne.symm eq))
        simp only [tally,this,show add x A y = A y by simp [add,eq],Nat.add_assoc]

abbrev Pair (α : Type) := α × Bool
def supp (S : Mask (Pair α)) : Mask α := fun i => S (i,false) ∨ S (i,true)
def both (S : Mask (Pair α)) : Mask α := fun i => S (i,false) ∧ S (i,true)
variable (c : Count α) (M : Rank α)
def val (S : Mask (Pair α)) := c.c (supp S) + M.r (both S)

theorem delta (i : α) (b : Bool) (S : Mask (Pair α)) :
    val c M (add (i,b) S) = val c M S +
      (if S (i,b) then 0 else if S (i,!b) then
        M.r (add i (both S)) - M.r (both S) else 1) := by
  by_cases h : S (i,b)
  · rw [ite_eq_left h, show add (i,b) S = S by funext y; simp [add]; grind, Nat.add_zero]
  rw [ite_eq_right h]
  unfold val
  by_cases k : S (i,!b)
  · rw [ite_eq_left k, show supp (add (i,b) S) = supp S by
          funext y; cases b <;> simp_all [add,supp] <;> grind,
        show both (add (i,b) S) = add i (both S) by
          funext y; cases b <;> simp_all [add,both] <;> grind]
    have := M.step i (both S)
    omega
  · have out : ¬ supp S i := by cases b <;> simp_all [supp]
    rw [ite_eq_right k, show supp (add (i,b) S) = add i (supp S) by
          funext y; cases b <;> simp [add,supp] <;> grind,
        show both (add (i,b) S) = both S by
          funext y; cases b <;> simp_all [add,both] <;> grind, c.step i _ out]
    omega

def series : Rank (Pair α) where
  r := val c M
  zero := by
    unfold val supp both
    simp [c.zero,M.zero]
  step := by
    rintro ⟨i,b⟩ S
    rw [delta]
    have := M.step i (both S)
    grind
  diminish := by
    rintro ⟨i,b⟩ S T sub
    rw [delta,delta]
    have := M.diminish i (both S) (both T) (fun _ h => ⟨sub _ h.1,sub _ h.2⟩)
    have := M.step i (both T)
    have p := sub (i,b)
    have q := sub (i,!b)
    grind

def marked (p : Pair α) := p.2 = true
def copies (B : Mask α) : Mask (Pair α) := fun p => marked p ∧ B p.1
def before (P : α → α → Prop) (p : Pair α) : Mask (Pair α) :=
  fun q => q.2 = false ∧ (q.1 = p.1 ∨ P q.1 p.1)

/-- A shield using only marked copies must contain every original winner,
even for a partial comparison transcript. -/
theorem contains {P : α → α → Prop} {B : Mask α}
    (safe : SpanDelay.shields (series c M) (copies B) marked (before P))
    (i : α) (T : Mask α) (earlier : ∀ j, P j i → T j)
    (win : M.r T < M.r (add i T)) : B i := by
  apply Classical.byContradiction; intro no
  let S := Freeze.join (copies B) (before P (i,true))
  have a : ¬ S (i,true) := by simp [S,Freeze.join,copies,before,no]
  have b : S (i,false) := by simp [S,Freeze.join,before]
  have d : Sub (both S) T := by
    intro j h
    simp [both,S,Freeze.join,copies,marked,before] at h
    exact earlier j (h.1.resolve_left (by rintro rfl; exact no h.2))
  have h : val c M (add (i,true) S) ≤ val c M S := safe (i,true) rfl
  rw [delta,ite_eq_right a,Bool.not_true,ite_eq_left b] at h
  have := Rank.smaller d win
  omega


/-- Even allowing arbitrary contractions, a tight shield cannot spend
a single unmarked element. No order hypothesis on P is needed. -/
theorem pureShield {P : α → α → Prop} {W : Mask (Pair α)}
    (safe : SpanDelay.shields (series c M) W marked (before P))
    (xs : List α) (full : ∀ x, x ∈ xs)
    (count : ∀ A, c.c A = sizeOfMask A xs)
    (tight : (series c M).r W ≤ M.r allItems) :
    W = copies (fun i => W (i,true)) := by
  let N := series c M
  let U : Mask (Pair α) := fun p => p.2 = false
  let V := Freeze.join W U
  let ys := xs.map (fun i => (i,true))
  have z : tally (LocalOrder.pick N V allItems) ys = 0 := by
    suffices ∀ ts : List α, tally (LocalOrder.pick N V allItems)
        (ts.map fun i => (i,true)) = 0 from this xs
    intro ts
    induction ts with
    | nil => rfl
    | cons i ts ih =>
      have no : ¬ LocalOrder.pick N V allItems (i,true) (ts.map fun j => (j,true)) := by
        intro win
        apply Nat.not_lt_of_ge (safe (i,true) rfl)
        apply Rank.smaller _ win.2
        intro p h
        exact .inl (Or.imp_right (fun k => k.1) h)
      simp only [List.map_cons,tally,ih,ite_eq_right no]
  have eq := LocalOrder.total N V allItems ys
  rw [z,Nat.add_zero,show LocalOrder.pool V allItems ys = allItems by
    funext p; obtain ⟨i,b⟩ := p
    cases b <;> simp [LocalOrder.pool,V,Freeze.join,U,seen,ys,allItems,full]] at eq
  have valAll : N.r allItems = c.c allItems + M.r allItems := by
    change val c M _ = _
    unfold val supp both allItems
    simp
  have out (i : α) : ¬ W (i,false) := by
    intro h
    let A : Mask α := fun j => j ≠ i
    let zs := xs.map (fun j => (j,false))
    let Q : Mask (Pair α) := fun p => A p.1
    have t := LocalOrder.total N W Q zs
    rw [show LocalOrder.pool W Q zs = V by
      funext p; obtain ⟨j,b⟩ := p
      cases b <;> simp [LocalOrder.pool,V,Freeze.join,U,seen,zs,full,Q,A] <;> grind] at t
    have le : tally (LocalOrder.pick N W Q) zs ≤ c.c A := by
      rw [count]
      unfold zs sizeOfMask
      clear eq t full count z ys zs
      induction xs with
      | nil => exact Nat.le_refl 0
      | cons j js ih =>
        simp only [List.map_cons,tally]
        have sub : LocalOrder.pick N W Q (j,false) (js.map fun k => (k,false)) → A j :=
          fun p => p.1
        grind
    have ac := c.step i A (by simp [A])
    rw [show add i A = allItems by funext j; simp [add,A,allItems]; grind] at ac
    change N.r W ≤ _ at tight
    omega
  funext p; obtain ⟨i,b⟩ := p
  cases b <;> simp [copies,marked,out]

/-- With the tight price every occurrence is classified exactly. -/
theorem decode {P : α → α → Prop} {B : Mask α}
    (safe : SpanDelay.shields (series c M) (copies B) marked (before P))
    (xs : List α) (full : ∀ x, x ∈ xs)
    (count : ∀ A, c.c A = sizeOfMask A xs)
    (tight : (series c M).r (copies B) ≤ M.r allItems)
    (valid : ∀ i t, (∃ s, xs = s ++ i::t) → ∀ j, P j i → j ∈ t) :
    ∀ i t, (∃ s, xs = s ++ i::t) → (B i ↔ takeItem M allItems i t) := by
  have cost : sizeOfMask B xs ≤ M.r allItems := by
    change val c M (copies B) ≤ _ at tight
    unfold val at tight
    rw [show supp (copies B) = B by funext i; simp [supp,copies,marked],count] at tight
    omega
  have eq := greedy_rank M allItems xs
  rw [show seen allItems xs = allItems by funext i; simp [seen,full]] at eq
  have aux (ys : List α) (tail : ∃ s, xs = s ++ ys) :
      sizeOfMask B ys ≥ tally (takeItem M allItems) ys ∧
      (sizeOfMask B ys ≤ tally (takeItem M allItems) ys →
        ∀ i t, (∃ s, ys = s ++ i::t) → (B i ↔ takeItem M allItems i t)) := by
    induction ys with
    | nil => simp [sizeOfMask,tally]
    | cons i t ih =>
      obtain ⟨s,e⟩ := tail
      obtain ⟨le,step⟩ := ih ⟨s ++ [i],by simp [e]⟩
      have inc : takeItem M allItems i t → B i :=
        fun h => contains c M safe i _ (fun j p => ⟨valid i t ⟨s,e⟩ j p,trivial⟩) h.2
      unfold sizeOfMask at *
      simp only [tally]
      constructor
      · grind
      intro bound j u occ
      obtain ⟨v,f⟩ := occ
      cases v with
      | nil => simp at f; obtain ⟨rfl,rfl⟩ := f; grind
      | cons a v =>
        simp at f
        exact step (by grind) j u ⟨v,f.2⟩
  exact (aux xs ⟨[],rfl⟩).2 (by omega)

theorem reduction {P : α → α → Prop} {W : Mask (Pair α)}
    (safe : SpanDelay.shields (series c M) W marked (before P))
    (xs : List α) (full : ∀ x, x ∈ xs)
    (count : ∀ A, c.c A = sizeOfMask A xs)
    (tight : (series c M).r W ≤ M.r allItems)
    (valid : ∀ i t, (∃ s, xs = s ++ i::t) → ∀ j, P j i → j ∈ t) :
    ∀ i t, (∃ s, xs = s ++ i::t) → (W (i,true) ↔ takeItem M allItems i t) := by
  have e := pureShield c M safe xs full count tight
  rw [e] at safe tight
  exact decode c M safe xs full count tight valid

end
end LinearMatroid.SeriesShield
