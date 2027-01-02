import LinearMatroid.HallReverse
import LinearMatroid.HallPair

/-! Independent representatives from public prerequisites of actual
exchange partners. -/
namespace LinearMatroid.HallPrereq
open InversionMatch DirectExchange ExchangeCover SwapComponents HallPair HallReverse
variable {α : Type} {M : Rank α} {p q : Order α} {P A : α → α → Prop}
  {G K I : Mask α} {x y : α}

def guardAt (M : Rank α) (p : Order α) (P A : α → α → Prop)
    (G : Mask α) (x t : α) := G t ∧ (t = x ∨ hit M P A p t x)

def pool (M : Rank α) (p : Order α) (P A : α → α → Prop)
    (G : Mask α) (x z : α) :=
  ∃ t, guardAt M p P A G x t ∧ (z = t ∨ P z t)

/-- Every public ideal containing the guards kills the column. -/
theorem kill (hp : respects P p) (hq : respects A q)
    (tr : ∀ i j k, A i j → A j k → A i k)
    (sub : ∀ i j, P i j → A i j)
    (fixed : ∀ r, respects A r → ∀ i, win M r i ↔ G i)
    (w : win M p x) (ik : ideal P I)
    (all : ∀ t, guardAt M p P A G x t → I t) :
    ¬ raises M x (ctx p I x) := by
  intro h
  obtain ⟨t,v⟩ := choose q hq tr fixed w h
  apply v.fresh
  apply all
  refine ⟨v.newWin,?_⟩
  by_cases e : t = x
  · exact Or.inl e
  exact Or.inr ⟨w,v.exchange P hp (fun _ r i j a => r _ _ (sub i j a)) ik e,
    v.forward e⟩

/-- Scan any ideal killing x. Even after conditioning on the retained
representatives, one of its labels must still raise rank. -/
theorem extract (hp : respects P p) (ik : ideal P I)
    (dead : ¬raises M x (ctx p I x)) (h : raises M x (ctx p K x)) :
    ∃ z, I z ∧ raises M z (ctx p K x) := by
  obtain ⟨r,_,pr,_⟩ := front hp ik
  let J := ctx p K x
  have stop : ¬raises M x (scan J r p.size) := by
    intro w
    apply dead
    refine Rank.smaller ?_ w
    rintro i (a|a)
    · exact Or.inr ((pr i).mp a)
    · exact Or.inl (Or.inr a)
  obtain ⟨z,l,a,b⟩ := blocker h _ stop
  refine ⟨z,(pr z).mpr l,Rank.smaller (B := scan J r (r.pos z)) (fun _ k => Or.inl k) ?_⟩
  let D := scan J r (r.pos z)
  change M.r D < M.r (add x D) at a
  change ¬ M.r (add z D) < M.r (add x (add z D)) at b
  change M.r D < M.r (add z D)
  have eq : add x (add z D) = add z (add x D) := by funext i; unfold add; grind
  rw [eq] at b
  have := M.step z (add x D)
  omega

structure Choice (M : Rank α) (p : Order α) (P A : α → α → Prop)
    (G K : Mask α) (x z : α) : Prop where
  fixed : G x → z = x
  gain : raises M z (ctx p K x)
  fresh : ¬ K z
  member : pool M p P A G x z
  late : z ≠ x → p.pos x < p.pos z
  prefer : ¬guardAt M p P A G x z →
    ∀ t, guardAt M p P A G x t → ¬raises M t (ctx p K x)

theorem pickOne (hp : respects P p) (hq : respects A q)
    (tr : ∀ i j k, A i j → A j k → A i k)
    (tp : ∀ i j k, P i j → P j k → P i k)
    (sub : ∀ i j, P i j → A i j)
    (fixed : ∀ r, respects A r → ∀ i, win M r i ↔ G i)
    (w : win M p x) (h : raises M x (ctx p K x)) :
    ∃ z, Choice M p P A G K x z := by
  let D := guardAt M p P A G x
  let L := pool M p P A G x
  have build (z : α) (gz : G x → z = x) (a : raises M z (ctx p K x)) (l : L z)
      (b : ¬ D z → ∀ t, D t → ¬raises M t (ctx p K x)) :
      ∃ z, Choice M p P A G K x z := by
    have n : ¬ ctx p K x z := by
      intro i
      have eq : add z (ctx p K x) = ctx p K x := by funext u; unfold add; grind
      unfold raises at a
      rw [eq] at a
      omega
    refine ⟨z,gz,a,fun i => n (Or.inl i),l,?_,b⟩
    intro ne
    have e : p.pos z ≠ p.pos x := fun g => ne (p.inj g)
    have v : ¬p.pos z < p.pos x := fun g => n (Or.inr g)
    omega
  by_cases g : G x
  · have d : D x := ⟨g,Or.inl rfl⟩
    exact build x (fun _ => rfl) h ⟨x,d,Or.inl rfl⟩ (fun n => False.elim (n d))
  by_cases e : ∃ t, D t ∧ raises M t (ctx p K x)
  · obtain ⟨t,d,a⟩ := e
    exact build t (fun k => False.elim (g k)) a ⟨t,d,Or.inl rfl⟩
      (fun n => False.elim (n d))
  have il : ideal P L := by
    rintro i j a ⟨t,d,b⟩
    exact ⟨t,d,Or.inr (b.elim (fun eq => eq ▸ a) (tp _ _ _ a))⟩
  have dead := kill hp hq tr sub fixed w il (fun t d => ⟨t,d,Or.inl rfl⟩)
  obtain ⟨z,l,a⟩ := extract hp il dead h
  exact build z (fun k => False.elim (g k)) a l (fun _ t d v => e ⟨t,d,v⟩)

theorem maintain (pv : Choice M p P A G K x y) (h : intact M p K (p.pos x+1)) :
    intact M p (add y K) (p.pos x) := by
  intro z lt wz
  let J := ctx p K z
  have a : raises M z J := h z (by omega) wz
  have b : raises M y (add z J) := by
    refine Rank.smaller ?_ pv.gain
    rintro i (rfl|k|k)
    · exact Or.inr lt
    · exact Or.inl k
    · exact Or.inr (Nat.lt_trans k lt)
  have eq : ctx p (add y K) z = add y J := by
    funext i; unfold J ctx scan add; grind
  rw [eq]
  have comm : add y (add z J) = add z (add y J) := by funext i; unfold add; grind
  have := M.step y J
  unfold raises at *
  rw [comm] at b
  omega

inductive Run (M : Rank α) (p : Order α) (P A : α → α → Prop) (G : Mask α) :
    Mask α → Nat → Prop where
  | done (K : Mask α) : Run M p P A G K 0
  | skip {K : Mask α} {j : Nat} : (∀ x, p.pos x = j → ¬ win M p x) →
      Run M p P A G K j → Run M p P A G K (j+1)
  | take {K : Mask α} {x y : α} : Choice M p P A G K x y →
      Run M p P A G (add y K) (p.pos x) → Run M p P A G K (p.pos x+1)

theorem build (hp : respects P p) (hq : respects A q)
    (tr : ∀ i j k, A i j → A j k → A i k)
    (tp : ∀ i j k, P i j → P j k → P i k)
    (sub : ∀ i j, P i j → A i j)
    (fixed : ∀ r, respects A r → ∀ i, win M r i ↔ G i) :
    Run M p P A G (fun _ => False) p.size := by
  suffices ∀ j K, intact M p K j → Run M p P A G K j from
    this _ _ (fun z _ w => Rank.smaller (fun _ h => h.elim False.elim id) w)
  intro j
  induction j with
  | zero => exact fun _ _ => .done _
  | succ j ih =>
    intro K h
    by_cases e : ∃ x, p.pos x = j ∧ win M p x
    · obtain ⟨x,rfl,w⟩ := e
      obtain ⟨z,c⟩ := pickOne hp hq tr tp sub fixed w (h x (by omega) w)
      exact .take c (ih _ (maintain c h))
    · exact .skip (fun x eq w => e ⟨x,eq,w⟩)
        (ih K (fun z lt w => h z (by omega) w))

open Classical in
noncomputable def count (M : Rank α) (p : Order α) (X : Mask α) : Nat → Nat
  | 0 => 0
  | j+1 => count M p X j + if ∃ x, p.pos x = j ∧ win M p x ∧ X x then 1 else 0

/-- All columns with their entire partner sets inside I, counted by
position without duplicates, fit in the rank of the ideal. -/
theorem bound {X : Mask α} {j : Nat} (run : Run M p P A G K j)
    (ik : ideal P I) (covers : ∀ x t, X x → guardAt M p P A G x t → I t) :
    count M p X j + M.r (fun z => K z ∧ I z) ≤ M.r I := by
  classical
  induction run with
  | done K =>
    rw [count]
    simp only [Nat.zero_add]
    -- Monotonicity on a finite order follows by adding I in order.
    let U : Nat → Mask α := fun n z => (K z ∨ p.pos z < n) ∧ I z
    have mono (n : Nat) : M.r (U 0) ≤ M.r (U n) := by
      induction n with
      | zero => exact Nat.le_refl _
      | succ n ih =>
        by_cases h : ∃ z, p.pos z = n ∧ I z
        · obtain ⟨z,e,a⟩ := h
          have eq : U (n+1) = add z (U n) := by
            funext i
            have iff : i = z ↔ p.pos i = n := ⟨fun g => g ▸ e,fun g => p.inj (g.trans e.symm)⟩
            unfold U add
            grind
          rw [eq]
          exact Nat.le_trans ih (M.step _ _).1
        · have eq : U (n+1) = U n := by
            funext i
            have := fun e a => h ⟨i,e,a⟩
            unfold U; grind
          rwa [eq]
    have top : U p.size = I := by funext i; simp [U,p.bound]
    have bot : U 0 = fun z => K z ∧ I z := by funext i; simp [U]
    rw [← bot]
    exact (top ▸ mono p.size : M.r (U 0) ≤ M.r I)
  | skip h _ ih =>
    rw [count,ite_eq_right (by rintro ⟨i,e,w,_⟩; exact h i e w)]
    simpa using ih
  | @take K x z c _ ih =>
    let L := fun v => K v ∧ I v
    rw [count]
    by_cases iz : I z
    · have eq : (fun v => add z K v ∧ I v) = add z L := by
        funext i; unfold L add; grind
      rw [eq] at ih
      have g : M.r L < M.r (add z L) := Rank.smaller (fun _ h => Or.inl h.1) c.gain
      change _ + M.r L ≤ _
      split <;> omega
    · have eq : (fun v => add z K v ∧ I v) = L := by
        funext i; unfold L add; grind
      rw [eq] at ih
      rw [ite_eq_right (by
        rintro ⟨v,e,_,h⟩
        have same := p.inj e
        subst v
        obtain ⟨t,d,a⟩ := c.member
        exact iz (a.elim (fun k => k.symm ▸ covers x t h d)
          (fun k => ik z t k (covers x t h d))))]
      simpa using ih

end LinearMatroid.HallPrereq
