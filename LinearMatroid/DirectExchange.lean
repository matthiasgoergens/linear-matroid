import LinearMatroid.FreeShore

/-! Every changed winner has a direct possible exchange with a changed loser. -/
namespace LinearMatroid.DirectExchange
open InversionMatch SwapComponents ExchangeCover
variable {α : Type} {M : Rank α} {p q : Order α} {R : α → α → Prop}
  {x : α} {S : Mask α}

def raises (M : Rank α) (x : α) (A : Mask α) := M.r A < M.r (add x A)

def scan (S : Mask α) (q : Order α) (j : Nat) : Mask α :=
  fun z => S z ∨ q.pos z < j

theorem step (S : Mask α) (q : Order α) (y : α) :
    scan S q (q.pos y + 1) = add y (scan S q (q.pos y)) := by
  funext z
  have e : z = y ↔ q.pos z = q.pos y := ⟨fun h => h ▸ rfl, fun h => q.inj h⟩
  simp only [scan,add,e]
  apply propext
  by_cases h : S z <;> simp [h] <;> omega

theorem blocker (start : raises M x S) (j : Nat)
    (stop : ¬ raises M x (scan S q j)) :
    ∃ y, q.pos y < j ∧ raises M x (scan S q (q.pos y)) ∧
      ¬ raises M x (add y (scan S q (q.pos y))) := by
  induction j with
  | zero =>
    have e : scan S q 0 = S := by funext z; simp [scan]
    exact False.elim (stop (e.symm ▸ start))
  | succ j ih =>
    by_cases h : raises M x (scan S q j)
    · by_cases e : ∃ y, q.pos y = j
      · obtain ⟨y,rfl⟩ := e
        rw [step] at stop
        exact ⟨y,by omega,h,stop⟩
      · have eq : scan S q (j+1) = scan S q j := by
          funext z
          have : q.pos z ≠ j := fun u => e ⟨z,u⟩
          unfold scan
          apply propext
          by_cases h : S z <;> simp [h] <;> omega
        exact False.elim (stop (eq.symm ▸ h))
    · obtain ⟨y,l,a,b⟩ := ih h
      exact ⟨y,by omega,a,b⟩

theorem search (hp : respects R p) (hq : respects R q)
    (j : Nat) (bound : j ≤ q.pos x) (r : Nat) (xr : p.pos x < r)
    (idealS : ideal R S) (small : ∀ z, S z → p.pos z < r)
    (early : ∀ z, p.pos z < p.pos x → S z)
    (corner : ∀ z, p.pos z < r → q.pos z < j → S z)
    (start : raises M x S) (stop : ¬ raises M x (scan S q j)) :
    ∃ y, win M q y ∧ ¬ win M p y ∧ edge M R x y ∧
      p.pos x < p.pos y ∧ q.pos y < q.pos x := by
  induction j using Nat.strongRecOn generalizing S r with
  | ind j ih =>
    obtain ⟨y,yj,live,dead⟩ := blocker start j stop
    let A := scan S q (q.pos y)
    have ya : ¬ A y := by
      intro a
      have e : add y A = A := by
        funext z
        exact propext ⟨fun h => h.elim (fun d => d.symm ▸ a) id,Or.inr⟩
      exact dead (e.symm ▸ (show raises M x A from live))
    have ry : r ≤ p.pos y :=
      Nat.le_of_not_gt fun h => ya (Or.inl (corner y h yj))
    have xy : p.pos x < p.pos y := by omega
    have yx : q.pos y < q.pos x := by omega
    have commute : add y (add x A) = add x (add y A) := by
      funext z; unfold add; grind
    change M.r A < M.r (add x A) at live
    change ¬ M.r (add y A) < M.r (add x (add y A)) at dead
    have hy := M.step y (add x A)
    rw [commute] at hy
    have ay : M.r A < M.r (add y A) := by omega
    by_cases py : win M p y
    · let B : Mask α := fun z => S z ∨ (p.pos z < p.pos y ∧ q.pos z < q.pos y)
      have sub : Sub B A := fun z h => h.imp_right And.right
      have xb := Rank.smaller sub live
      have bp : ∀ z, B z → p.pos z < p.pos y :=
        fun z h => h.elim (fun hz => Nat.lt_of_lt_of_le (small z hz) ry) And.left
      have yb := Rank.smaller (A := add x B) (B := fun z => p.pos z < p.pos y)
        (M := M) (x := y) (fun z h => h.elim (fun d => d.symm ▸ xy) (bp z)) py
      rw [show add y (add x B) = add x (add y B) by funext z; unfold add; grind] at yb
      have now : raises M x (add y B) := by
        have := M.step y B
        unfold raises
        omega
      have ii : ideal R (add y B) := by
        intro z t e h
        refine Or.inr ?_
        rcases h with d|a|⟨a,b⟩
        · subst t; exact Or.inr ⟨hp _ _ e,hq _ _ e⟩
        · exact Or.inl (idealS _ _ e a)
        · exact Or.inr ⟨Nat.lt_trans (hp _ _ e) a,Nat.lt_trans (hq _ _ e) b⟩
      have eq : scan (add y B) q (q.pos y) = add y A := by
        funext z; unfold A B scan add; grind
      refine ih (q.pos y) yj (Nat.le_of_lt yx) (p.pos y+1) (by omega) ii ?_
        (fun z h => Or.inr (Or.inl (early z h))) ?_ now ?_
      · intro z h
        rcases h with d|b
        · subst z; omega
        · exact Nat.lt_succ_of_lt (bp z b)
      · intro z a b
        by_cases d : p.pos z = p.pos y
        · exact Or.inl (p.inj d)
        · exact Or.inr (Or.inr ⟨by omega,b⟩)
      · rw [eq]; exact dead
    · refine ⟨y,Rank.smaller (fun _ h => Or.inr h) ay,py,?_,xy,yx⟩
      refine ⟨fun d => Nat.lt_irrefl _ (d ▸ xy),A,?_,⟨?_,fun z e => Or.inl (early z (hp _ _ e))⟩,
        ⟨ya,fun z e => Or.inr (hq _ _ e)⟩,by omega⟩
      · exact fun z t e h => h.imp (idealS _ _ e) (Nat.lt_trans (hq _ _ e))
      · intro a
        have e : add x A = A := by
          funext z
          exact propext ⟨fun h => h.elim (fun d => d.symm ▸ a) id,Or.inr⟩
        exact Nat.lt_irrefl _ (e ▸ live)

theorem opposite (hp : respects R p) (hq : respects R q)
    (a : win M p x) (b : ¬ win M q x) :
    ∃ y, win M q y ∧ ¬ win M p y ∧ edge M R x y ∧
      p.pos x < p.pos y ∧ q.pos y < q.pos x := by
  let S : Mask α := fun z => p.pos z < p.pos x
  refine search hp hq (q.pos x) (Nat.le_refl _) (p.pos x+1) (by omega)
    (S := S) (fun _ _ e h => Nat.lt_trans (hp _ _ e) h)
    (fun _ h => Nat.lt_succ_of_lt h) (fun _ h => h) ?_ a ?_
  · intro z l t
    have d : p.pos z ≠ p.pos x := fun e => Nat.lt_irrefl _ (p.inj e ▸ t)
    unfold S; omega
  · exact fun h => b (Rank.smaller (fun _ u => Or.inr u) h)

/-- Adding winners among the neighbours cannot turn x into a winner. -/
theorem localAnti (hp : respects R p) (hq : respects R q)
    (incl : ∀ y, edge M R x y → win M q y → win M p y) :
    win M p x → win M q x := by
  intro a
  apply Classical.byContradiction
  intro b
  obtain ⟨y,w,l,e,_⟩ := opposite hp hq a b
  exact l (incl y e w)

/-- The membership bits on a vertex cover uniquely specify the basis. -/
theorem decode (hp : respects R p) (hq : respects R q)
    {W : Mask α} (cov : FreeShore.covers M R W)
    (same : ∀ y, W y → (win M p y ↔ win M q y)) (x : α) :
    win M p x ↔ win M q x := by
  by_cases h : W x
  · exact same x h
  · exact ⟨localAnti hp hq (fun y e => (same y ((cov _ _ e).resolve_left h)).mpr),
      localAnti hq hp (fun y e => (same y ((cov _ _ e).resolve_left h)).mp)⟩

end LinearMatroid.DirectExchange
