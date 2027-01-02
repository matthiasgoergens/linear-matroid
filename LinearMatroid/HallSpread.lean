import LinearMatroid.HallReorder

/-! Hall's inequality after allowing a partner to pass a charge
to a later winner of the second answer order. -/
namespace LinearMatroid.HallSpread
open InversionMatch ExchangeCover SwapComponents DirectExchange HallPair HallDelay
variable {α : Type} {M : Rank α} {P A B : α → α → Prop}
    {p q r : Order α} {x y : α} {S : Mask α}

/-- A dot implies a forced exchange no later than its column. -/
theorem earlierHit (hr : respects P r) (hq : respects A q)
    (tr : ∀ i j k, A i j → A j k → A i k)
    (sub : ∀ i j, P i j → A i j)
    (fixed : ∀ u v, respects A u → respects A v → ∀ i, win M u i → win M v i)
    (d : dot M r q x y) (loss : ¬ win M r y) :
    ∃ z, hit M P A r y z ∧ r.pos z ≤ r.pos x := by
  have ne : y ≠ x := fun h => loss (h.symm ▸ source d)
  have lt := direction (transpose d) ne
  have live := late hq fixed tr (source (transpose d))
  have dead : ¬ raises M y (scan (pre A y) r (r.pos x + 1)) := by
    intro w
    apply (transpose d).2
    apply Rank.smaller _ w
    intro i hi
    exact hi.imp_left fun l => ⟨fun h => Nat.lt_irrefl _ (h ▸ l),
      fun e => Nat.lt_asymm l (hq _ _ e)⟩
  have ik : ideal P (pre A y) := fun i j e => down tr y i j (sub i j e)
  have av : avail P (pre A y) y := by
    refine ⟨fun h => h.1 rfl,?_⟩
    intro i e
    have l := hq i y (sub i y e)
    exact ⟨fun h => Nat.lt_irrefl _ (h ▸ l),fun g => Nat.lt_asymm l (hq _ _ g)⟩
  have force (v : α) (l : r.pos v < r.pos x + 1) (n : ¬ pre A y v) : A y v := by
    apply Classical.byContradiction
    exact fun e => n ⟨by intro h; subst v; omega,e⟩
  obtain ⟨z,⟨w,e,⟨a,l⟩,b⟩,_⟩ := pick (A := fun i j => A i j ∧ r.pos j ≤ r.pos x)
    hr ik av _ lt (fun v l n => ⟨force v l n,Nat.le_of_lt_succ l⟩) live dead
  exact ⟨z,⟨w,e,a,b⟩,l⟩

def spread (B : α → α → Prop) (N : Mask α) (x : α) :=
  ∃ z, N z ∧ (z = x ∨ B z x)

/-- We only need the second order to preserve reversals on potential hits. -/
theorem hall (hp : respects B p) (hq : respects A q)
    (ta : ∀ i j k, A i j → A j k → A i k)
    (tb : ∀ i j k, B i j → B j k → B i k)
    (pa : ∀ i j, P i j → A i j) (pb : ∀ i j, P i j → B i j)
    (fa : ∀ u v, respects A u → respects A v → ∀ i, win M u i → win M v i)
    (fb : ∀ u, respects B u → ∀ i, win M u i ↔ win M p i)
    (keep : ∀ i j, S i → win M p j → A i j → edge M P i j →
      p.pos i < p.pos j → B i j)
    (ys : List α) (nd : ys.Nodup)
    (miss : ∀ y ∈ ys, S y ∧ win M q y ∧ ¬win M p y) :
    ∃ zs : List α, zs.Nodup ∧ zs.length = ys.length ∧
      ∀ x ∈ zs, win M p x ∧ spread B (partner M P A S p) x := by
  let N := partner M P A S p
  let D := fun v => ¬ spread B N v
  have id : ideal B D := by
    rintro i j e h ⟨z,n,g⟩
    exact h ⟨z,n,Or.inr (g.elim (fun u => u.symm ▸ e) (fun l => tb _ _ _ l e))⟩
  obtain ⟨r,hr,pref,_⟩ := front hp id
  have rp : respects P r := fun i j e => hr i j (pb i j e)
  have qp : respects P q := fun i j e => hq i j (pa i j e)
  have lost (y : α) (h : y ∈ ys) : ¬win M r y :=
    fun w => (miss y h).2.2 ((fb r hr y).mp w)
  obtain ⟨ps,eq,dist,good⟩ := ExchangeCover.matching rp qp ys nd
    (fun y h => ⟨(miss y h).2.1,lost y h⟩)
  refine ⟨ps.map Prod.fst,dist,by simp [← eq],?_⟩
  intro x hx
  obtain ⟨⟨u,y⟩,e,rfl⟩ := List.mem_map.mp hx
  have hy : y ∈ ys := by rw [← eq]; exact List.mem_map_of_mem e
  have d : dot M r q u y := (good _ e).1
  refine ⟨(fb r hr u).mp (source d),?_⟩
  obtain ⟨z,⟨w,ed,a,l⟩,le⟩ := earlierHit rp hq ta pa fa d (lost y hy)
  have wz := (fb r hr z).mp w
  have sy := (miss y hy).1
  have lt : p.pos z < p.pos y := by
    have ne : p.pos y ≠ p.pos z := fun g => ed.1 (p.inj g)
    have n : ¬ p.pos y < p.pos z :=
      fun g => Nat.lt_asymm l (hr _ _ (keep y z sy wz a ed g))
    omega
  have nz : N z := ⟨wz,y,sy,ed,a,lt⟩
  apply Classical.byContradiction
  intro h
  exact (pref z).mpr (Nat.lt_of_le_of_lt le ((pref u).mp h)) ⟨z,nz,Or.inl rfl⟩


/-- Reorder a transcript ideal to the front, preserving the order
on both sides. Its old winners are fixed by the dot bijection. -/
theorem move {I : Mask α} (hp : respects B p) (id : ideal B I) :
    ∃ r : Order α, respects B r ∧ (∀ i, I i ↔ r.pos i < p.size) ∧
      (∀ i, ¬ I i → win M r i → win M p i) ∧
      ∀ i, I i → win M p i → dot M p r i i := by
  let C := fun i j => B i j ∨ (I i ∧ I j ∧ p.pos i < p.pos j)
  have cp : respects C p := fun i j h => h.elim (hp i j) (fun g => g.2.2)
  have ic : ideal C I := fun i j h hj => h.elim (fun e => id i j e hj) (fun e => e.1)
  obtain ⟨r,hr,pr,st⟩ := front cp ic
  refine ⟨r,fun i j e => hr i j (Or.inl e),pr,fun i n w =>
    Rank.smaller (fun j l => st j i n l) w,?_⟩
  intro i hi w
  constructor
  · apply Rank.smaller _ w
    intro j l
    rcases l with l | l
    · exact l
    have hj := (pr j).mpr (Nat.lt_trans l ((pr i).mp hi))
    change p.pos j < p.pos i
    have ne : p.pos j ≠ p.pos i := fun e => Nat.lt_irrefl _ (p.inj e ▸ l)
    have ng : ¬ p.pos i < p.pos j := fun e =>
      Nat.lt_asymm l (hr i j (Or.inr ⟨hi,hj,e⟩))
    omega
  · unfold live
    have eq : add i (rect p r i (r.pos i + 1)) = rect p r i (r.pos i + 1) := by
      funext j; unfold add rect; grind
    rw [eq]
    exact Nat.lt_irrefl _

/-- Removing an upset can promote losers. Use identity on promotions,
then dots on the remaining targets. A second dot bijection transports
the distinct charges back to the original predicted basis. -/
theorem transcript {I : Mask α} (hp : respects B p) (hq : respects A q)
    (ta : ∀ i j k, A i j → A j k → A i k)
    (pa : ∀ i j, P i j → A i j) (pb : ∀ i j, P i j → B i j)
    (fa : ∀ u v, respects A u → respects A v → ∀ i, win M u i → win M v i)
    (id : ideal B I)
    (settled : ∀ i j, S i → I j → A i j → edge M P i j → B i j)
    (miss : ∀ y, S y → win M q y ∧ ¬win M p y) :
    ∀ ys : List α, ys.Nodup → (∀ y ∈ ys, S y) →
    ∃ zs : List α, zs.Nodup ∧ zs.length = ys.length ∧
      ∀ x ∈ zs, win M p x ∧ ¬ I x := by
  obtain ⟨r,hr,pr,out,stay⟩ := move (M := M) hp id
  have rp : respects P r := fun i j e => hr i j (pb i j e)
  let link := fun y x => (I x ∧ x = y) ∨ (¬ I x ∧ dot M r q x y)
  have find (y : α) (sy : S y) :
      ∃ x, win M r x ∧ link y x ∧ (I x → ¬win M p x) := by
    obtain ⟨w,l⟩ := miss y sy
    by_cases h : win M r y
    · have i : I y := Classical.byContradiction fun n => l (out y n h)
      exact ⟨y,h,Or.inl ⟨i,rfl⟩,fun _ => l⟩
    obtain ⟨x,d⟩ := existsDot w r
    have e := transpose d
    obtain ⟨z,⟨_,ed,a,lt⟩,le⟩ := earlierHit rp hq ta pa fa e h
    have n : ¬ I x := fun i => Nat.lt_asymm lt (hr y z (settled y z sy
      ((pr z).mpr (Nat.lt_of_le_of_lt le ((pr x).mp i))) a ed))
    exact ⟨x,source e,Or.inr ⟨n,e⟩,fun i => False.elim (n i)⟩
  have uniq (y v x : α) (a : link y x) (b : link v x) : y = v := by
    rcases a with ⟨i,h⟩|⟨n,d⟩ <;> rcases b with ⟨j,g⟩|⟨m,e⟩
    · exact h.symm.trans g
    · exact False.elim (m i)
    · exact False.elim (n j)
    · exact unique d e
  let pair := fun y z => ∃ x, link y x ∧ dot M r p x z ∧ ¬ I z
  suffices ∀ ys : List α, ys.Nodup → (∀ y ∈ ys, S y) →
      ∃ ps : List (α × α), ps.map Prod.fst = ys ∧ (ps.map Prod.snd).Nodup ∧
        ∀ e ∈ ps, pair e.1 e.2 by
    intro ys nd mem
    obtain ⟨ps,eq,dist,h⟩ := this ys nd mem
    refine ⟨ps.map Prod.snd,dist,by simp [← eq],?_⟩
    intro z hz
    obtain ⟨u,e,rfl⟩ := List.mem_map.mp hz
    obtain ⟨_,_,d,n⟩ := h u e
    exact ⟨source (transpose d),n⟩
  intro ys
  induction ys with
  | nil => exact fun _ _ => ⟨[],rfl,by simp,by simp⟩
  | cons y ys ih =>
    intro nd mem
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨ps,eq,dist,h⟩ := ih tail (fun v hv => mem v (by simp [hv]))
    obtain ⟨x,w,a,g⟩ := find y (mem y (by simp))
    obtain ⟨z,d⟩ := existsDot w p
    have n : ¬ I z := by
      intro iz
      have wz := source (transpose d)
      have ex := unique (transpose d) (stay z iz wz)
      subst x
      exact g iz wz
    refine ⟨(y,z)::ps,by simp [eq],List.nodup_cons.mpr ⟨?_,dist⟩,?_⟩
    · intro hz
      obtain ⟨⟨v,u⟩,e,rfl⟩ := List.mem_map.mp hz
      obtain ⟨b,k,f,_⟩ := h _ e
      have ex := unique (transpose d) (transpose f)
      subst b
      have ev : y = v := uniq y v x a k
      apply fresh
      rw [← eq,ev]
      exact List.mem_map_of_mem e
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | e
      · exact ⟨x,a,d,n⟩
      · exact h u e

end LinearMatroid.HallSpread
