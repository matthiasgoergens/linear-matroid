import LinearMatroid.HallDelay

/-! A nonpartner dot can move to a winner outside the test by
one adjacent swap in the first answer cell. -/
namespace LinearMatroid.HallSwitch
open InversionMatch SwapComponents ExchangeCover DirectExchange HallDelay
variable {α : Type} {M : Rank α} {R A : α → α → Prop}
  {G S : Mask α} {p q : Order α} {x y : α}

def flipAt (M : Rank α) (p : Order α) (x : α) (K : Mask α) (u : α) :=
  let J := fun i => (p.pos i < p.pos x ∨ K i)
  raises M x J ∧ ¬ raises M x (add u J)

def switchAt (M : Rank α) (R A : α → α → Prop) (S : Mask α) (p : Order α) (x y z : α) :=
  win M p x ∧ ¬ partner M R A S p x ∧ ¬ A y x ∧ (z = x ∨ A z x) ∧
    ∃ K, ideal A K ∧ avail A K y ∧ avail A K z ∧ flipAt M p x K y ∧ flipAt M p x K z

def switch (M : Rank α) (R A : α → α → Prop) (S : Mask α) (p : Order α) (y z : α) :=
  ∃ x, switchAt M R A S p x y z

open Classical in
theorem first (hq : respects A q) (tr : ∀ i j k, A i j → A j k → A i k) (x : α) :
    ∃ r : Order α, respects A r ∧ ∀ i, r.pos i < r.pos x → A i x := by
  let f := fun i => if A i x then 0 else if i = x then 1 else 2
  let r := ExchangeSaturation.refineOrder q f 3 (by intro i; unfold f; split <;> grind)
  refine ⟨r,?_,?_⟩
  · intro i j h
    have le : f i ≤ f j := by unfold f; split <;> split <;> grind
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q.size le) (hq _ _ h)
  · intro i h
    have ne : i ≠ x := fun e => Nat.lt_irrefl _ (e ▸ h)
    have nx : ¬ A x x := fun e => Nat.lt_irrefl _ (hq _ _ e)
    apply Classical.byContradiction
    intro n
    change f i * q.size + q.pos i < f x * q.size + q.pos x at h
    simp [f,n,ne,nx] at h
    have := q.bound x
    omega

theorem move (hp : respects R p) (hq : respects A q)
    (sub : ∀ i j, R i j → A i j)
    (tr : ∀ i j k, A i j → A j k → A i k)
    (fixed : ∀ t, respects A t → ∀ i, win M t i ↔ G i)
    (losers : ∀ u, S u → ¬ win M p u) (sy : S y) (no : ¬win M p y) (d : dot M p q x y)
    (bad : ¬ partner M R A S p x) :
    ∃ z, G z ∧ ¬ S z ∧ q.pos y < q.pos z ∧ switchAt M R A S p x y z := by
  have wx := source d
  have ne : y ≠ x := fun h => no (h.symm ▸ wx)
  have hqr : respects R q := fun i j h => hq i j (sub i j h)
  obtain ⟨e,yx,xy⟩ := square hqr hp (transpose d) ne
  have a : ¬ A y x := fun h => bad ⟨wx,y,sy,e,h,xy⟩
  obtain ⟨r,hr,anc⟩ := first hq tr x
  let I := rect p q x (q.pos y)
  have dead : ¬ raises M x (scan I r (r.pos x+1)) := by
    let U := scan I r (r.pos x+1)
    have hx : U x := Or.inr (Nat.lt_succ_self _)
    have eq : add x U = U := by funext i; unfold add; grind
    change ¬ M.r U < M.r (add x U)
    rw [eq]; omega
  obtain ⟨z,lt,w,l⟩ := blocker (M := M) (x := x) (S := I) d.1 _ dead
  have zx : z = x ∨ A z x := by
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq|h
    · exact Or.inl (r.inj eq)
    · exact Or.inr (anc _ h)
  let K := fun i => q.pos i < q.pos y ∨ r.pos i < r.pos z
  let J := scan I r (r.pos z)
  have fresh : ¬ J z := by
    intro h
    have eq : add z J = J := by funext u; unfold add; grind
    exact l (eq.symm ▸ (show raises M x J from w))
  have later : q.pos y < q.pos z := by
    have neq : q.pos z ≠ q.pos y := fun h => zx.elim
      (fun eq => ne ((q.inj h).symm.trans eq)) (fun az => a (q.inj h ▸ az))
    have neg : ¬ q.pos z < q.pos y := fun h => fresh (Or.inl (Or.inr h))
    omega
  have comm : add z (add x J) = add x (add z J) := by funext u; unfold add; grind
  have wz : M.r J < M.r (add z J) := by
    change M.r J < M.r (add x J) at w
    change ¬ M.r (add z J) < M.r (add x (add z J)) at l
    have step := M.step z (add x J)
    rw [comm] at step
    omega
  have gz := (fixed r hr z).mp (Rank.smaller (fun _ h => Or.inr h) wz)
  have idealK : ideal A K := fun i j ij h =>
    h.imp (Nat.lt_trans (hq i j ij)) (Nat.lt_trans (hr i j ij))
  have nz : ¬ S z := by
    intro sz
    rcases zx with eq|az
    · subst z
      exact losers x sz wx
    have h := hr _ _ az
    have rev : p.pos x < p.pos z := by
      have neq : p.pos z ≠ p.pos x := fun e => Nat.lt_irrefl _ (p.inj e ▸ h)
      have neg : ¬ p.pos z < p.pos x := fun u => fresh (Or.inl (Or.inl u))
      omega
    apply bad
    refine ⟨wx,z,sz,⟨fun e => Nat.lt_irrefl _ (e ▸ h),J,?_,⟨fresh,?_⟩,⟨?_,?_⟩,?_⟩,az,rev⟩
    · intro i j ij u
      exact u.imp (fun v => v.imp (Nat.lt_trans (hp i j ij)) (Nat.lt_trans (hqr i j ij)))
        (Nat.lt_trans (hr i j (sub i j ij)))
    · exact fun i u => Or.inr (hr i z (sub _ _ u))
    · unfold J scan I rect; omega
    · exact fun i u => Or.inl (Or.inl (hp i x u))
    · change M.r J < M.r (add x J) at w
      change ¬ M.r (add z J) < M.r (add x (add z J)) at l
      rw [comm]; omega
  refine ⟨z,gz,nz,later,wx,bad,a,zx,K,idealK,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · rintro (h|h)
    · exact Nat.lt_irrefl _ h
    · exact a (anc y (by omega))
  · exact fun i h => Or.inl (hq i y h)
  · unfold K; omega
  · exact fun i h => Or.inr (hr i z h)
  · have eq : (fun i => p.pos i < p.pos x ∨ K i) = J := by
      funext i; unfold K J scan I rect; exact propext or_assoc.symm
    simp only [flipAt,eq]
    refine ⟨⟨w,?_⟩,w,l⟩
    have b := d.2
    unfold live at b
    rw [nextRect] at b
    exact fun h => b (Rank.smaller (fun _ k => k.imp_right Or.inl) h)

theorem switchHall {D : Mask α} (hp : respects R p) {t : Order α} (ht : respects A t)
    (sub : ∀ i j, R i j → A i j)
    (tr : ∀ i j k, A i j → A j k → A i k)
    (fixed : ∀ t, respects A t → ∀ i, win M t i ↔ G i)
    (inside : ∀ u, S u → G u) (losers : ∀ u, S u → ¬win M p u)
    (small : Sub D S)
    (del : ∀ y v, D y → G v → ¬ S v → switch M R A S p y v → ¬ t.pos y < t.pos v)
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
  apply Classical.byContradiction
  intro bad
  obtain ⟨z,gz,nz,lt,sw⟩ := move hp ht sub tr fixed losers (small y dy)
    (losers _ (small y dy)) (good _ e).1 bad
  exact del y z dy gz nz ⟨_,sw⟩ lt

/-- Orders may differ between nonpartners. They need agree only
when the two columns could consume the same outside winner. -/
theorem separate (hp : respects R p)
    (sub : ∀ i j, R i j → A i j)
    (tr : ∀ i j k, A i j → A j k → A i k)
    (fixed : ∀ t, respects A t → ∀ i, win M t i ↔ G i)
    (losers : ∀ u, S u → ¬win M p u)
    (X : Type) (col : X → α) (inj : ∀ i j, col i = col j → i = j)
    (wins : ∀ i, win M p (col i)) (bad : ∀ i, ¬ partner M R A S p (col i))
    (ord : X → Order α) (ext : ∀ i, respects A (ord i))
    (del : ∀ i y v, S y → G v → ¬ S v → switchAt M R A S p (col i) y v →
      ¬ (ord i).pos y < (ord i).pos v)
    (agree : ∀ i j t, G t → ¬ S t →
      (∃ u, respects A u ∧ dot M p u (col i) t) →
      (∃ v, respects A v ∧ dot M p v (col j) t) → ord i = ord j) :
    ∃ f : X → α, (∀ i, G (f i) ∧ ¬ S (f i)) ∧ ∀ i j, f i = f j → i = j := by
  have ex (i : X) : ∃ y, dot M p (ord i) (col i) y ∧ G y ∧ ¬ S y := by
    obtain ⟨y,d⟩ := existsDot (wins i) (ord i)
    refine ⟨y,d,(fixed _ (ext i) _).mp (source (transpose d)),?_⟩
    intro sy
    obtain ⟨z,gz,nz,lt,sw⟩ := move hp (ext i) sub tr fixed losers sy
      (losers y sy) d (bad i)
    exact del i y z sy gz nz sw lt
  let f := fun i => Classical.choose (ex i)
  have spec (i : X) : dot M p (ord i) (col i) (f i) ∧ G (f i) ∧ ¬ S (f i) :=
    Classical.choose_spec (ex i)
  refine ⟨f,fun i => (spec i).2,?_⟩
  intro i j h
  have a := (spec i).1
  have b := (spec j).1
  rw [← h] at b
  have eq := agree i j _ (spec i).2.1 (spec i).2.2 ⟨_,ext i,a⟩ ⟨_,ext j,b⟩
  rw [eq] at a
  exact inj i j (unique (transpose a) (transpose b))

end LinearMatroid.HallSwitch
