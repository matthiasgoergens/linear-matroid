import LinearMatroid.ExchangeSaturation
import LinearMatroid.DirectExchange

/-! Delay a Hall test set in the first cell. Repair only the label
on the test side, preserving the distinct second-order partners. -/
namespace LinearMatroid.HallDelay
open InversionMatch SwapComponents ExchangeCover DirectExchange
variable {α : Type} {M : Rank α} {R A : α → α → Prop}
  {G S : Mask α} {p q : Order α} {x y : α}

def partner (M : Rank α) (R A : α → α → Prop) (S : Mask α) (p : Order α) (x : α) :=
  win M p x ∧ ∃ z, S z ∧ edge M R z x ∧ A z x ∧ p.pos x < p.pos z

/-- Two singletons that each kill a live marginal are parallel. -/
theorem triangle {J : Mask α} {z : α} (w : raises M x J)
    (a : ¬ raises M x (add y J)) (b : ¬ raises M x (add z J)) :
    M.r (add y J) + M.r (add z J) > M.r J + M.r (add y (add z J)) := by
  have c (u : α) : add u (add x J) = add x (add u J) := by
    funext v; unfold add; grind
  have hy := M.step y (add x J)
  have hz := M.step z (add x J)
  have uy := M.step y J
  rw [c y] at hy
  rw [c z] at hz
  have d := M.diminish y (add x J) (add x (add z J))
    (fun _ h => h.imp_right Or.inr)
  have e : add y (add x (add z J)) = add x (add y (add z J)) := by
    funext v; unfold add; grind
  rw [c y,e] at d
  have := M.step x (add y (add z J))
  unfold raises at *
  omega

/-- When y was delayed, x has a forced partner in S even if the
original dot did not give a compulsory comparison. -/
theorem localRepair (hp : respects R p) (hq : respects R q)
    (tr : ∀ i j k, A i j → A j k → A i k)
    (early : ∀ w, ∃ r : Order α, respects R r ∧ (∀ v, win M r v ↔ G v) ∧
      ∀ v, r.pos v < r.pos w → A v w)
    (delayed : ∀ v, G v → ¬ S v → edge M R y v → q.pos y < q.pos v → A y v)
    (losers : ∀ u, S u → ¬ win M p u) (sy : S y) (no : ¬win M p y) (d : dot M p q x y) :
    partner M R A S p x := by
  have wx := source d
  have ne : y ≠ x := fun h => no (h.symm ▸ wx)
  obtain ⟨e,yx,xy⟩ := square hq hp (transpose d) ne
  refine ⟨wx,?_⟩
  by_cases a : A y x
  · exact ⟨y,sy,e,a,xy⟩
  obtain ⟨r,hr,fst,anc⟩ := early x
  have lost : ¬ win M r x := fun w =>
    a (delayed x ((fst x).mp w) (fun h => losers _ h wx) e yx)
  let I := rect p q x (q.pos y)
  have live : raises M x I := d.1
  have dead : ¬ raises M x (scan I r (r.pos x)) :=
    fun w => lost (Rank.smaller (fun _ h => Or.inr h) w)
  obtain ⟨z,zx,w,l⟩ := blocker live _ dead
  let J := scan I r (r.pos z)
  have fresh : ¬ J z := by
    intro h
    have eq : add z J = J := by funext u; unfold add; grind
    exact l (eq.symm ▸ (show raises M x J from w))
  have rev : p.pos x < p.pos z := by
    have neq : p.pos z ≠ p.pos x := fun h => Nat.lt_irrefl _ (p.inj h ▸ zx)
    have neg : ¬ p.pos z < p.pos x := fun h => fresh (Or.inl (Or.inl h))
    omega
  have az := anc _ zx
  have later : q.pos y < q.pos z := by
    have neq : q.pos z ≠ q.pos y := fun h => a (q.inj h ▸ az)
    have neg : ¬ q.pos z < q.pos y := fun h => fresh (Or.inl (Or.inr h))
    omega
  have yz : edge M R y z := by
    refine ⟨fun h => Nat.lt_irrefl _ (h ▸ later),J,?_,⟨?_,?_⟩,⟨fresh,?_⟩,?_⟩
    · intro i j ij h
      exact h.imp (fun u => u.imp (Nat.lt_trans (hp i j ij)) (Nat.lt_trans (hq i j ij)))
        (Nat.lt_trans (hr i j ij))
    · rintro ((h|h)|h)
      · exact Nat.lt_asymm xy h
      · exact Nat.lt_irrefl _ h
      · exact a (anc y (Nat.lt_trans h zx))
    · exact fun i h => Or.inl (Or.inr (hq i y h))
    · exact fun i h => Or.inr (hr i z h)
    · apply triangle (J := J) w _ l
      have bad := d.2
      unfold InversionMatch.live at bad
      rw [nextRect] at bad
      exact fun h => bad (Rank.smaller (fun _ k => k.imp_right Or.inl) h)
  have comm : add z (add x J) = add x (add z J) := by funext u; unfold add; grind
  change M.r J < M.r (add x J) at w
  change ¬ M.r (add z J) < M.r (add x (add z J)) at l
  have step := M.step z (add x J)
  rw [comm] at step
  have wz : M.r J < M.r (add z J) := by omega
  have gz := (fst z).mp (Rank.smaller (fun _ h => Or.inr h) wz)
  have sz : S z := Classical.byContradiction fun h =>
    a (tr y z x (delayed _ gz h yz later) az)
  refine ⟨z,sz,⟨fun h => Nat.lt_irrefl _ (h ▸ zx),J,?_,⟨fresh,?_⟩,⟨?_,?_⟩,?_⟩,az,rev⟩
  · intro i j ij h
    exact h.imp (fun u => u.imp (Nat.lt_trans (hp i j ij)) (Nat.lt_trans (hq i j ij)))
      (Nat.lt_trans (hr i j ij))
  · exact fun i h => Or.inr (hr i z h)
  · unfold J scan I rect; omega
  · exact fun i h => Or.inl (Or.inl (hp i x h))
  · rw [comm]; omega

def nested (A : α → α → Prop) (S T : Mask α) :=
  ∀ y z, S y → S z → ∀ t, T t → A z t → ¬ A y t →
    ∀ v, T v → A y v → A z v

def locallyNested (E : α → α → Prop) (A : α → α → Prop) (S T : Mask α) :=
  ∀ y z, S y → S z → ∀ t, T t → E y t → A z t → ¬ A y t →
    ∀ v, T v → A y v → A z v

def credit (A : α → α → Prop) (S T : Mask α) (u : α) : Mask α :=
  fun z => S z ∧ ∀ v, T v → (u = v ∨ A u v) → A z v

open Classical in
theorem count {D F : Mask α} (xs : List α) (h : Sub D F) :
    sizeOfMask D xs ≤ sizeOfMask F xs ∧ sizeOfMask F xs ≤ xs.length ∧
    (∀ u ∈ xs, F u → ¬ D u → sizeOfMask D xs < sizeOfMask F xs) := by
  induction xs with
  | nil => simp [sizeOfMask,tally]
  | cons a xs ih =>
    obtain ⟨l,r,t⟩ := ih
    have := h a
    simp only [sizeOfMask,tally,List.length_cons,List.mem_cons] at *
    refine ⟨?_,?_,?_⟩
    · split <;> split <;> grind
    · split <;> omega
    · rintro u (rfl|mem) f d
      · simp [f,d]; omega
      · have := t u mem f d
        split <;> split <;> grind

theorem localDelay {E : α → α → Prop} {T : Mask α} (xs : List α) (full : ∀ i, i ∈ xs)
    (base : respects A q) (tr : ∀ i j k, A i j → A j k → A i k)
    (dis : ∀ i, S i → ¬T i) (n : locallyNested E A S T) :
    ∃ t : Order α, respects A t ∧ ∀ i j, S i → T j → E i j → t.pos i < t.pos j → A i j := by
  let f := credit A S T
  let score := fun x => sizeOfMask (f x) xs
  have cap (i : α) : score i < xs.length+1 :=
    Nat.lt_succ_of_le (count (D := f i) (F := f i) xs (fun _ e => e)).2.1
  let t := ExchangeSaturation.refineOrder q score _ cap
  refine ⟨t,?_,?_⟩
  · intro i j e
    have mono : score i ≤ score j := by
      apply (count (D := f i) (F := f j) xs ?_).1
      rintro z ⟨s,h⟩
      exact ⟨s,fun v tv u => h v tv (Or.inr (u.elim (fun eq => eq ▸ e) (tr i j v e)))⟩
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q.size mono) (base i j e)
  · intro i j si tj ed lt
    apply Classical.byContradiction
    intro neg
    have sub : Sub (f j) (f i) := by
      rintro z ⟨sz,zj⟩
      refine ⟨sz,?_⟩
      rintro v tv (rfl|iv)
      · exact False.elim (dis i si tv)
      · exact n i z si sz j tj ed (zj j tj (Or.inl rfl)) neg v tv iv
    have self : f i i := by
      refine ⟨si,?_⟩
      rintro v tv (rfl|iv)
      · exact False.elim (dis i si tv)
      · exact iv
    have low : score j < score i := (count xs sub).2.2 i (full i) self
      (fun h => neg (h.2 j tj (Or.inl rfl)))
    have u := Nat.mul_le_mul_right q.size low
    rw [Nat.succ_mul] at u
    change score i * q.size + q.pos i < score j * q.size + q.pos j at lt
    have := q.bound j
    omega

theorem delay {T : Mask α} (xs : List α) (full : ∀ i, i ∈ xs)
    (base : respects A q) (tr : ∀ i j k, A i j → A j k → A i k)
    (dis : ∀ i, S i → ¬T i) (n : nested A S T) :
    ∃ t : Order α, respects A t ∧ ∀ i j, S i → T j → t.pos i < t.pos j → A i j := by
  obtain ⟨t,h,d⟩ := localDelay (E := fun _ _ => True) xs full base tr dis
    (fun y z sy sz v tv _ => n y z sy sz v tv)
  exact ⟨t,h,fun i j si tj => d i j si tj trivial⟩

/-- Delay only across possible exchanges. -/
theorem localHall {D : Mask α} (hp : respects R p) {t : Order α} (ht : respects A t)
    (sub : ∀ i j, R i j → A i j)
    (tr : ∀ i j k, A i j → A j k → A i k)
    (fixed : ∀ t, respects A t → ∀ i, win M t i ↔ G i)
    (early : ∀ w, ∃ r : Order α, respects R r ∧ (∀ v, win M r v ↔ G v) ∧
      ∀ v, r.pos v < r.pos w → A v w)
    (inside : ∀ u, S u → G u) (losers : ∀ u, S u → ¬win M p u)
    (small : Sub D S)
    (del : ∀ y v, D y → G v → ¬ S v → edge M R y v → t.pos y < t.pos v → A y v)
    (ys : List α) (nd : ys.Nodup) (mem : ∀ y ∈ ys, D y) :
    ∃ zs : List α, zs.Nodup ∧ zs.length = ys.length ∧
      ∀ x ∈ zs, partner M R A S p x := by
  have hr : respects R t := fun i j e => ht i j (sub i j e)
  have miss (y : α) (hy : y ∈ ys) : win M t y ∧ ¬win M p y :=
    ⟨(fixed t ht y).mpr (inside y (small y (mem y hy))),losers y (small y (mem y hy))⟩
  obtain ⟨ps,eq,dist,good⟩ := matching hp hr ys nd miss
  refine ⟨ps.map Prod.fst,dist,by simp [← eq],?_⟩
  intro x hx
  obtain ⟨⟨u,y⟩,e,rfl⟩ := List.mem_map.mp hx
  have dy : D y := mem y (by rw [← eq]; exact List.mem_map_of_mem e)
  exact localRepair hp hr tr early (fun v => del y v dy)
    losers (small y dy) (losers y (small y dy)) (good _ e).1

/-- D can omit difficult rows of S. The right side of the Hall
inequality still counts all partners of S. -/
theorem localNestingHall {D : Mask α} (xs : List α) (full : ∀ i, i ∈ xs)
    (hp : respects R p) (base : respects A q)
    (sub : ∀ i j, R i j → A i j)
    (tr : ∀ i j k, A i j → A j k → A i k)
    (fixed : ∀ t, respects A t → ∀ i, win M t i ↔ G i)
    (early : ∀ w, ∃ r : Order α, respects R r ∧ (∀ v, win M r v ↔ G v) ∧
      ∀ v, r.pos v < r.pos w → A v w)
    (inside : ∀ u, S u → G u) (losers : ∀ u, S u → ¬win M p u)
    (small : Sub D S) (n : locallyNested (edge M R) A D (fun i => G i ∧ ¬ S i))
    (ys : List α) (nd : ys.Nodup) (mem : ∀ y ∈ ys, D y) :
    ∃ zs : List α, zs.Nodup ∧ zs.length = ys.length ∧
      ∀ x ∈ zs, partner M R A S p x := by
  obtain ⟨t,ht,del⟩ := localDelay xs full base tr (fun i di h => h.2 (small i di)) n
  exact localHall hp ht sub tr fixed early inside losers small
    (fun y v dy gv nv => del y v dy ⟨gv,nv⟩) ys nd mem

/-- D can omit difficult rows of S. The right side of the Hall
inequality still counts all partners of S. -/
theorem hall {D : Mask α} (xs : List α) (full : ∀ i, i ∈ xs)
    (hp : respects R p) (base : respects A q)
    (sub : ∀ i j, R i j → A i j)
    (tr : ∀ i j k, A i j → A j k → A i k)
    (fixed : ∀ t, respects A t → ∀ i, win M t i ↔ G i)
    (early : ∀ w, ∃ r : Order α, respects R r ∧ (∀ v, win M r v ↔ G v) ∧
      ∀ v, r.pos v < r.pos w → A v w)
    (inside : ∀ u, S u → G u) (losers : ∀ u, S u → ¬win M p u)
    (small : Sub D S) (n : nested A D (fun i => G i ∧ ¬ S i))
    (ys : List α) (nd : ys.Nodup) (mem : ∀ y ∈ ys, D y) :
    ∃ zs : List α, zs.Nodup ∧ zs.length = ys.length ∧
      ∀ x ∈ zs, partner M R A S p x := by
  obtain ⟨t,ht,del⟩ := delay xs full base tr (fun i di h => h.2 (small i di)) n
  exact localHall hp ht sub tr fixed early inside losers small
    (fun y v dy gv nv _ => del y v dy ⟨gv,nv⟩) ys nd mem

end LinearMatroid.HallDelay
