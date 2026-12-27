import LinearMatroid.WitnessCut

/-! Rearrange a triggering prefix to find a possible exchange that is
also compulsory for the guessed basis. -/
namespace LinearMatroid.SelfWitness
open Classical InversionMatch SwapComponents ExchangeCover ExchangeSaturation WitnessCut
noncomputable section
variable {α : Type} {M : Rank α} {p q : Order α} {P F : α → α → Prop}

def hit (M : Rank α) (p q : Order α) (P F : α → α → Prop) (x y : α) :=
  ¬win M p y ∧ edge M P x y ∧ q.pos y < q.pos x ∧ F x y

structure Setup (M : Rank α) (p q : Order α) (P F : α → α → Prop) : Prop where
  hp : respects F p
  hq : respects P q
  sub : ∀ x y, P x y → F x y
  trans : ∀ x y z, F x y → F y z → F x z
  fixed : ∀ t, respects F t → ∀ x, win M t x ↔ win M p x

theorem keyOrder (t : Order α) (s : α → Nat) (n : Nat) (cap : ∀ i, s i < n)
    (ht : respects F t) (mono : ∀ i j, F i j → s i ≤ s j) :
    respects F (refineOrder t s n cap) :=
  fun i j e => Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t.size (mono i j e)) (ht i j e)

theorem keyLt (t : Order α) (s : α → Nat) (n : Nat) (cap : ∀ i, s i < n)
    {i j : α} (h : s i < s j) :
    (refineOrder t s n cap).pos i < (refineOrder t s n cap).pos j := by
  have := Nat.mul_le_mul_right t.size h
  rw [Nat.succ_mul] at this
  have := t.bound i
  simp only [refineOrder]
  omega

theorem inside (h : Setup M p q P F) {t : Order α} (ht : respects F t)
    {x y : α} (ex : ExchangeSaturation.extra M p q x) (d : meetDot M t q x y) :
    ∃ u, hit M p q P F x u ∧ t.pos u ≤ t.pos y := by
  let s := fun i => if t.pos y < t.pos i then 2 else if i = x ∨ F x i then 1 else 0
  have cap (i : α) : s i < 3 := by unfold s; grind
  let b := refineOrder t s 3 cap
  have hb : respects F b := by
    apply keyOrder _ _ _ _ ht
    intro i j e
    have := ht i j e
    have imp : i = x ∨ F x i → F x j := fun u =>
      u.elim (fun a => a ▸ e) (fun v => h.trans x i j v e)
    unfold s
    grind
  have e : ExchangeSaturation.extra M b q x := ⟨(h.fixed b hb x).mpr ex.1,ex.2⟩
  obtain ⟨u,a⟩ := existsMeet e
  have uy : t.pos u ≤ t.pos y := by
    apply Nat.le_of_not_gt
    intro bad
    apply d.2.2.2
    apply Rank.smaller _ a.2.2.1
    intro v hv
    have g : t.pos v ≤ t.pos y ∧ q.pos v < q.pos x := by
      rcases hv with rfl|w
      · exact ⟨Nat.le_refl _,d.2.1⟩
      · exact ⟨Nat.le_of_lt w.1,w.2⟩
    refine ⟨keyLt t s 3 cap ?_,g.2⟩
    unfold s
    grind
  have xu : F x u := by
    by_cases yes : F x u
    · exact yes
    have ne : u ≠ x := by intro eq; subst u; exact Nat.lt_irrefl _ a.2.1
    have lt : s u < s x := by
      have := d.1
      simp [s, Nat.not_lt_of_ge uy,ne,yes,Nat.not_lt_of_ge (Nat.le_of_lt d.1)]
    exact False.elim (Nat.lt_asymm a.1 (keyLt t s 3 cap lt))
  obtain ⟨_,no,g,_,rev⟩ := legal (fun i j f => hb i j (h.sub i j f)) h.hq e a
  exact ⟨u,⟨fun w => no ((h.fixed b hb u).mpr w),g,rev,xu⟩,uy⟩

/-- An order may be chosen separately for each group of rows. -/
theorem assignment (h : Setup M p q P F) (S : Mask α) {t : Order α} (ht : respects F t)
    (late : ∀ x y u, S x → ¬win M p y → edge M P x y → q.pos y < q.pos x →
      hit M p q P F x u → t.pos u ≤ t.pos y → F x y) :
    ∃ D : α → α → Prop,
      (∀ x, S x → ExchangeSaturation.extra M p q x → ∃ y, D x y) ∧
      (∀ x z y, D x y → D z y → x = z) ∧
      ∀ x y, D x y → S x ∧ hit M p q P F x y := by
  refine ⟨fun x y => S x ∧ ExchangeSaturation.extra M p q x ∧ meetDot M t q x y,?_,?_,?_⟩
  · intro x sx ex
    obtain ⟨y,d⟩ := existsMeet (show ExchangeSaturation.extra M t q x from
      ⟨(h.fixed t ht x).mpr ex.1,ex.2⟩)
    exact ⟨y,sx,ex,d⟩
  · exact fun _ _ _ a b => single (flip a.2.2) (flip b.2.2)
  rintro x y ⟨sx,ex,d⟩
  obtain ⟨u,a,l⟩ := inside h ht ex d
  obtain ⟨_,no,g,_,rev⟩ := legal (M := M) (fun i j f => ht i j (h.sub i j f))
    h.hq ⟨(h.fixed t ht x).mpr ex.1,ex.2⟩ d
  have no' : ¬win M p y := fun w => no ((h.fixed t ht y).mpr w)
  exact ⟨sx,no',g,rev,late x y u sx no' g rev a l⟩


/-- Different errors cannot have the same unique hit. -/
theorem uniqueHit (h : Setup M p q P F) {x z u : α}
    (ex : ExchangeSaturation.extra M p q x) (ez : ExchangeSaturation.extra M p q z)
    (hx : ∀ y, hit M p q P F x y → y = u)
    (hz : ∀ y, hit M p q P F z y → y = u) : x = z := by
  let s := fun i => if i = u ∨ F u i then 1 else 0
  have cap (i : α) : s i < 2 := by unfold s; grind
  let t := refineOrder p s 2 cap
  have ht : respects F t := by
    apply keyOrder _ _ _ _ h.hp
    intro i j e
    have imp : i = u ∨ F u i → F u j := fun v =>
      v.elim (fun a => a ▸ e) (fun w => h.trans u i j w e)
    unfold s
    grind
  have force (v : α) (loss : ExchangeSaturation.extra M p q v)
      (one : ∀ y, hit M p q P F v y → y = u) : meetDot M t q v u := by
    have loss' : ExchangeSaturation.extra M t q v :=
      ⟨(h.fixed t ht v).mpr loss.1,loss.2⟩
    obtain ⟨y,d⟩ := existsMeet loss'
    obtain ⟨w,f,l⟩ := inside h ht loss d
    have eq := one w f
    subst w
    have step : y = u ∨ F u y := by
      apply Classical.byContradiction
      intro ne
      have lt : s y < s u := by simp [s,ne]
      exact Nat.not_lt_of_ge l (keyLt p s 2 cap lt)
    obtain ⟨_,no,g,_,rev⟩ := legal (fun i j a => ht i j (h.sub i j a)) h.hq loss' d
    have e : F v y := step.elim (fun a => a.symm ▸ f.2.2.2) (h.trans v u y f.2.2.2)
    have a := one y ⟨fun w => no ((h.fixed t ht y).mpr w),g,rev,e⟩
    exact a ▸ d
  exact single (flip (force x ex hx)) (flip (force z ez hz))

theorem onePerColumn (h : Setup M p q P F) (xs ys : List α) (nd : xs.Nodup)
    (outs : ∀ y, ¬win M p y → y ∈ ys) (S C : Mask α)
    (one : ∀ x, S x → ∀ y u, hit M p q P F x y → hit M p q P F x u → y = u)
    (paid : ∀ x, S x → ∀ y, hit M p q P F x y → C y) :
    count xs (fun x => S x ∧ ExchangeSaturation.extra M p q x) ≤ count ys C := by
  refine injectCount (fun x y => (S x ∧ ExchangeSaturation.extra M p q x) ∧
    hit M p q P F x y) _ _ xs ys nd ?_ ?_ ?_
  · intro x a
    obtain ⟨y,d⟩ := existsMeet a.2
    obtain ⟨u,b,_⟩ := inside h h.hp a.2 d
    exact ⟨u,a,b⟩
  · intro x z y a b
    exact uniqueHit h a.1.2 b.1.2 (fun _ v => one _ a.1.1 _ _ v a.2)
      (fun _ v => one _ b.1.1 _ _ v b.2)
  · intro x y a
    exact ⟨outs y a.2.1,paid x a.1.1 y a.2⟩

end
end LinearMatroid.SelfWitness
