import LinearMatroid.WitnessCut

/-! Localise each rank square using the row attaining the score. -/
namespace LinearMatroid.WitnessWindow
open Classical InversionMatch SwapComponents ExchangeCover ExchangeSaturation WitnessCut
noncomputable section
variable {α : Type}

def window (M : Rank α) (P F : α → α → Prop) (b : α → Order α) (x y z : α) :=
  x ≠ y ∧ ∃ U, ideal P U ∧ avail P U x ∧ avail P U y ∧
    (∀ v, U v → (z = v ∨ F z v) → (b z).pos v < (b z).pos y) ∧
    M.r (add x U) + M.r (add y U) > M.r U + M.r (add x (add y U))

structure Scores (F : α → α → Prop) (q : Order α) (S : Mask α)
    (s : α → Nat) (a : α → α) : Prop where
  hi : ∀ x, S x → q.pos x < s x
  attain : ∀ y, 0 < s y →
    S (a y) ∧ (a y = y ∨ F (a y) y) ∧ s y = q.pos (a y) + 1
  mono : ∀ x y, F x y → s x ≤ s y
  zero : ∀ i j, s i = 0 → s j = 0 → a i = a j

theorem localise {M : Rank α} {q : Order α} {P F : α → α → Prop}
    (p : Order α) (hp : respects F p) (hq : respects P q)
    (sub : ∀ x y, P x y → F x y)
    (fixed : ∀ t, respects F t → ∀ x, win M t x ↔ win M p x)
    (b : α → Order α) (hb : ∀ z, respects F (b z)) (m : Nat)
    (bound : ∀ z v, (b z).pos v < m)
    {S : Mask α} {s : α → Nat} {a : α → α} (h : Scores F q S s a) :
    ∃ D : α → α → Prop,
      (∀ x, S x → ExchangeSaturation.extra M p q x → ∃ y, D x y) ∧
      (∀ x z y, D x y → D z y → x = z) ∧
      ∀ x y, D x y → S x ∧ ExchangeSaturation.extra M p q x ∧ ¬win M p y ∧ q.pos y < q.pos x ∧
        ∃ z, S z ∧ F z y ∧ q.pos x ≤ q.pos z ∧ window M P F b x y z ∧
          (∀ v, S v → F v y → q.pos v ≤ q.pos z) := by
  let key := fun i => s i * m + (b (a i)).pos i
  have before (i j : α) (lt : s i < s j) : key i < key j := by
    have := Nat.mul_le_mul_right m lt
    rw [Nat.succ_mul] at this
    have := bound (a i) i
    unfold key
    omega
  have cap (i : α) : key i < (q.size+1)*m := by
    have u : s i ≤ q.size := by
      by_cases e : 0 < s i
      · have := (h.attain i e).2.2
        have := q.bound (a i)
        omega
      · omega
    have := Nat.mul_le_mul_right m u
    have := bound (a i) i
    rw [Nat.succ_mul]
    unfold key
    omega
  let t := refineOrder p key _ cap
  have ordered (i j : α) (lt : t.pos i < t.pos j) : key i ≤ key j := by
    apply Nat.le_of_not_gt
    intro e
    have := Nat.mul_le_mul_right p.size e
    rw [Nat.succ_mul] at this
    have := p.bound j
    change key i * p.size + p.pos i < key j * p.size + p.pos j at lt
    omega
  have same (i j : α) (eq : s i = s j) (pos : 0 < s j) : a i = a j := by
    have := (h.attain i (by omega)).2.2
    have := (h.attain j pos).2.2
    apply q.inj
    omega
  have ht : respects F t := by
    intro i j e
    have u : key i ≤ key j := by
      rcases Nat.lt_or_eq_of_le (h.mono i j e) with l|eq
      · exact Nat.le_of_lt (before i j l)
      by_cases pos : 0 < s j
      · unfold key
        rw [eq,same i j eq pos]
        exact Nat.add_le_add_left (Nat.le_of_lt (hb (a j) i j e)) _
      · unfold key
        rw [eq,h.zero i j (by omega) (by omega)]
        exact Nat.add_le_add_left (Nat.le_of_lt (hb (a j) i j e)) _
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right p.size u) (hp i j e)
  have he := fixed t ht
  refine ⟨fun x y => S x ∧ ExchangeSaturation.extra M p q x ∧ meetDot M t q x y,?_,?_,?_⟩
  · intro x sx ex
    obtain ⟨y,d⟩ := existsMeet (show ExchangeSaturation.extra M t q x from ⟨(he x).mpr ex.1,ex.2⟩)
    exact ⟨y,sx,ex,d⟩
  · exact fun _ _ _ u v => single (flip u.2.2) (flip v.2.2)
  rintro x y ⟨sx,ex,d⟩
  have tr : respects P t := fun i j e => ht i j (sub i j e)
  obtain ⟨_,no,_,lt,rev⟩ := legal tr hq ⟨(he x).mpr ex.1,ex.2⟩ d
  have le : s x ≤ s y := Nat.le_of_not_gt fun l =>
    Nat.not_lt_of_ge (ordered x y lt) (before y x l)
  have := h.hi x sx
  have pos : 0 < s y := by omega
  obtain ⟨sz,rel,eq⟩ := h.attain y pos
  refine ⟨sx,ex,fun w => no ((he y).mpr w),rev,a y,sz,?_,by omega,⟨?_,
    meet t q (t.pos y) (q.pos x),?_,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩,?_⟩
  · exact rel.resolve_left (by intro e; rw [e] at eq; omega)
  · intro e; subst x; omega
  · exact fun i j e u => ⟨Nat.lt_trans (tr i j e) u.1,Nat.lt_trans (hq i j e) u.2⟩
  · unfold meet; omega
  · exact fun v e => ⟨Nat.lt_trans (tr v x e) lt,hq v x e⟩
  · unfold meet; omega
  · exact fun v e => ⟨tr v y e,Nat.lt_trans (hq v y e) rev⟩
  · intro v hv anc
    have l := ordered v y hv.1
    have u := h.hi (a y) sz
    have g : s (a y) ≤ s v := anc.elim (fun e => e ▸ Nat.le_refl _) (h.mono _ _)
    have e : s v = s y := by
      have := Nat.le_of_not_gt fun l' => Nat.not_lt_of_ge l (before y v l')
      omega
    unfold key at l
    rw [same v y e pos,e] at l
    have ne : (b (a y)).pos v ≠ (b (a y)).pos y := by
      intro a'
      have := (b (a y)).inj a'
      subst v
      exact Nat.lt_irrefl _ hv.1
    omega
  · obtain ⟨_,_,u,v⟩ := d
    unfold raises at *
    omega
  · intro v sv f
    have := h.hi v sv
    have := h.mono v y f
    omega

/-- A cover may use any public overestimate of the two projections. -/
theorem certificate {M : Rank α} {q : Order α} {P F : α → α → Prop}
    (p : Order α) (hp : respects F p) (hq : respects P q)
    (sub : ∀ x y, P x y → F x y)
    (fixed : ∀ t, respects F t → ∀ x, win M t x ↔ win M p x)
    (b : α → Order α) (hb : ∀ z, respects F (b z)) (m : Nat)
    (bound : ∀ z v, (b z).pos v < m)
    (xs ys : List α) (nd : xs.Nodup) (outs : ∀ y, ¬win M p y → y ∈ ys)
    (L R C D : Mask α) (A B : α → α → Prop)
    (proj : ∀ x y z, win M p x → ¬win M p y → win M p z →
      F z y → window M P F b x y z → A x y ∧ B z y)
    (c : Covers (fun x y => A x y ∧ q.pos y < q.pos x)
      (fun z y => B z y ∧ q.pos y < q.pos z) L R C D)
    {s : α → Nat} {a : α → α}
    (h : Scores F q (fun x => win M p x ∧ keep L R x) s a) (k : Nat) :
    xs.length + k * ys.length +
      k * count xs (fun x => keep L R x ∧ ExchangeSaturation.extra M p q x) ≤
      count xs (keep L R) + count xs L + count xs R + k * (count ys C + count ys D) := by
  obtain ⟨T,e,i,g⟩ := localise p hp hq sub fixed b hb m bound h
  have u : count xs (fun x => keep L R x ∧ ExchangeSaturation.extra M p q x) ≤
      count ys (fun y => C y ∧ D y) := by
    refine injectCount T _ _ xs ys nd (fun x t => e x ⟨t.2.1,t.1⟩ t.2) i ?_
    intro x y t
    obtain ⟨⟨w,l⟩,_,no,v,z,⟨w',l'⟩,f,le,win'⟩ := g _ _ t
    obtain ⟨a',b'⟩ := proj _ _ _ w no w' f win'.1
    exact ⟨outs _ no,blocked c ⟨⟨x,l,a',v⟩,⟨z,l',b',Nat.lt_of_lt_of_le v le⟩⟩⟩
  rw [rebate ys C D c.bridge,Nat.mul_add]
  have := Nat.mul_le_mul_left k u
  have := rows xs L R
  omega

end
end LinearMatroid.WitnessWindow
