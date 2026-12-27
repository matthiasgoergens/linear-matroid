import LinearMatroid.SlidingSweep

/-! Row-specific scans. Sharing a sufficiently high part of two scans
prevents a repeated charge, even if their lower parts are unrelated. -/
namespace LinearMatroid.TreeCharges
open Classical InversionMatch SwapComponents ExchangeCover ExchangeSaturation SelfWitness TwoSuspects
noncomputable section
variable {α : Type} {M : Rank α} {p q : Order α} {P F : α → α → Prop}
  {S : Mask α}

/-- It suffices to compare the suffixes at the shared suspect. -/
theorem transfer (h : Setup M p q P F) (S : Mask α) (s : α → α → Nat)
    (m : Nat) (bound : ∀ x v, s x v < m)
    (mono : ∀ x i j, F i j → s x i ≤ s x j)
    (pos : ∀ x y, S x → hit M p q P F x y → 0 < s x y)
    (sound : ∀ x y, S x → ¬win M p y → edge M P x y → pre q x y →
      0 < s x y → F x y) :
    ∃ D : α → α → Prop,
      (∀ x, S x → Loss M p q x → ∃ y, D x y) ∧
      (∀ x y, D x y → S x ∧ hit M p q P F x y) ∧
      ∀ x z y, D x y → D z y → q.pos x < q.pos z →
        ∃ v, pre q x v ∧ s z y ≤ s z v ∧
          (s x y ≠ s z y ∨ s x v < s z v) := by
  let t := fun x => refineOrder p (s x) m (bound x)
  have ht (x : α) : respects F (t x) := keyOrder _ _ _ _ h.hp (mono x)
  let D := fun x y => S x ∧ Loss M p q x ∧ meetDot M (t x) q x y
  have good (x y : α) (u : D x y) : hit M p q P F x y := by
    obtain ⟨b,g,l⟩ := inside h (ht x) u.2.1 u.2.2
    obtain ⟨_,ny,e,_,rev⟩ := legal (fun i j w => ht x i j (h.sub i j w)) h.hq
      (show Loss M (t x) q x from ⟨(h.fixed _ (ht x) x).mpr u.2.1.1,u.2.1.2⟩) u.2.2
    have n : ¬win M p y := fun w => ny ((h.fixed _ (ht x) y).mpr w)
    have le : s x b ≤ s x y := Nat.le_of_not_gt fun bad =>
      Nat.not_lt_of_ge l (keyLt p (s x) _ (bound x) bad)
    exact ⟨n,e,rev,sound x y u.1 n e rev (Nat.lt_of_lt_of_le (pos x b u.1 g) le)⟩
  refine ⟨D,?_,fun x y u => ⟨u.1,good x y u⟩,?_⟩
  · intro x sx ex
    obtain ⟨y,w⟩ := existsMeet (show Loss M (t x) q x from
      ⟨(h.fixed _ (ht x) x).mpr ex.1,ex.2⟩)
    exact ⟨y,sx,ex,w⟩
  intro x z y a b l
  apply Classical.byContradiction
  intro bad
  apply push _ (flip a.2.2).2.2.2 (flip b.2.2).2.2.1
  intro v e
  rcases e with rfl|e
  · exact ⟨l,ht z _ _ (good _ _ a).2.2.2⟩
  refine ⟨Nat.lt_trans e.1 l,?_⟩
  rcases Nat.lt_or_ge (s z v) (s z y) with lt|le
  · exact keyLt p (s z) _ (bound z) lt
  have eq : s x y = s z y := Classical.byContradiction fun f =>
    bad ⟨v,e.1,le,Or.inl f⟩
  have ge : s z v ≤ s x v := Nat.le_of_not_gt fun f => bad ⟨v,e.1,le,Or.inr f⟩
  have lt := e.2
  change s x v * p.size + p.pos v < s x y * p.size + p.pos y at lt
  change s z v * p.size + p.pos v < s z y * p.size + p.pos y
  rw [eq] at lt
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right p.size ge) _) lt

/-- Nested partitions, numbered from small blocks to large blocks. -/
structure Levels (α : Type) where
  top : Nat
  near : Nat → α → α → Prop
  self : ∀ k x, near k x x
  swap : ∀ k x z, near k x z → near k z x
  join : ∀ k x z v, near k x z → near k z v → near k x v
  grow : ∀ i j x z, i ≤ j → near i x z → near j x z
  base : ∀ x z, near 0 x z → x = z

private theorem maximum (A : Nat → Prop) (h : A 0) (t : Nat) :
    ∃ m, m ≤ t ∧ A m ∧ ∀ i, i ≤ t → A i → i ≤ m := by
  induction t with
  | zero => exact ⟨0,Nat.le_refl _,h,fun _ e _ => e⟩
  | succ t ih =>
    by_cases e : A (t+1)
    · exact ⟨_,Nat.le_refl _,e,fun _ l _ => l⟩
    obtain ⟨m,b,a,f⟩ := ih
    refine ⟨m,by omega,a,fun i hi u => f i ?_ u⟩
    have : i ≠ t+1 := fun g => e (g ▸ u)
    omega

/-- Every eligible common block can spend its column at most once. -/
theorem tree (h : Setup M p q P F) (S : Mask α) (L : Levels α) (A : α → α → Prop)
    (mono : ∀ x i j, F i j → A x i → A x j)
    (pos : ∀ x y, S x → hit M p q P F x y → A x y)
    (sound : ∀ x y, S x → ¬win M p y → edge M P x y → pre q x y →
      A x y → F x y) :
    ∃ D : α → α → Prop,
      (∀ x, S x → Loss M p q x → ∃ y, D x y) ∧
      (∀ x y, D x y → S x ∧ hit M p q P F x y) ∧
      ∀ x z y k, D x y → D z y → k ≤ L.top → L.near k x z →
        (∀ u, S u → L.near k x u → A u y) → x = z := by
  let ok := fun x v (n : Nat) => n = 0 ∨ ∀ u, S u → L.near (n-1) x u → A u v
  let best := fun x v => maximum (ok x v) (Or.inl rfl) (L.top+1)
  let s := fun x v => (best x v).choose
  have fits (x v : α) : ok x v (s x v) := (best x v).choose_spec.2.1
  have maxs (x v : α) (n : Nat) (l : n ≤ L.top+1) (o : ok x v n) : n ≤ s x v :=
    (best x v).choose_spec.2.2 n l o
  have bound (x v : α) : s x v ≤ L.top+1 := (best x v).choose_spec.1
  have sm (x i j : α) (e : F i j) : s x i ≤ s x j :=
    maxs x j _ (bound x i) ((fits x i).imp_right fun f u su l => mono u i j e (f u su l))
  have sp (x y : α) (sx : S x) (g : hit M p q P F x y) : 0 < s x y := by
    apply maxs x y 1 (by omega)
    exact Or.inr fun u _ l => (L.base x u l) ▸ pos x y sx g
  have ss (x y : α) (sx : S x) (n : ¬win M p y) (e : edge M P x y)
      (w : pre q x y) (l : 0 < s x y) : F x y :=
    sound x y sx n e w ((fits x y).resolve_left (Nat.ne_of_gt l) x sx (L.self _ _))
  obtain ⟨D,ex,g,coll⟩ := transfer h S s (L.top+2) (fun x v => Nat.lt_succ_of_le (bound x v)) sm sp ss
  have copy (x z v : α) (k : Nat) (xz : L.near k x z) (l : k < s z v) : s z v ≤ s x v := by
    apply maxs x v _ (bound z v)
    refine Or.inr fun u su xu => ?_
    exact (fits z v).resolve_left (by omega) u su
      (L.join _ z x u (L.grow k _ z x (by omega) (L.swap _ _ _ xz)) xu)
  have distinct (x z y : α) (k : Nat) (dx : D x y) (dz : D z y) (b : k ≤ L.top)
      (xz : L.near k x z) (f : ∀ u, S u → L.near k x u → A u y)
      (lt : q.pos x < q.pos z) : False := by
    have a : k < s x y := maxs x y (k+1) (by omega) (Or.inr f)
    have l := copy z x y k (L.swap _ _ _ xz) a
    have eq := Nat.le_antisymm l (copy x z y k xz (by omega))
    obtain ⟨v,_,ge,bad⟩ := coll x z y dx dz lt
    exact bad.elim (fun e => e eq) (fun e => Nat.not_lt_of_ge (copy x z v k xz (by omega)) e)
  refine ⟨D,ex,g,?_⟩
  intro x z y k dx dz b xz f
  exact q.inj (Nat.le_antisymm
    (Nat.le_of_not_gt (distinct z x y k dz dx b (L.swap _ _ _ xz)
      (fun u su l => f u su (L.join _ x z u xz l))))
    (Nat.le_of_not_gt (distinct x z y k dx dz b xz f)))

/-- Prioritise hits by any F extension. Reusing y requires a new
higher-priority hit at the later row. -/
theorem priority (h : Setup M p q P F) (S : Mask α) :
    ∃ D : α → α → Prop,
      (∀ x, S x → Loss M p q x → ∃ y, D x y) ∧
      (∀ x y, D x y → S x ∧ hit M p q P F x y) ∧
      ∀ x z y, D x y → D z y → q.pos x < q.pos z →
        ∃ w, p.pos y < p.pos w ∧ hit M p q P F z w ∧ ¬hit M p q P F x w := by
  let ok := fun x v (n : Nat) => n = 0 ∨ ∃ w, hit M p q P F x w ∧
    (w = v ∨ F w v) ∧ p.pos w + 1 = n
  let best := fun x v => maximum (ok x v) (Or.inl rfl) p.size
  let s := fun x v => (best x v).choose
  have fits (x v : α) : ok x v (s x v) := (best x v).choose_spec.2.1
  have maxs (x v : α) (n : Nat) (l : n ≤ p.size) (o : ok x v n) : n ≤ s x v :=
    (best x v).choose_spec.2.2 n l o
  have bound (x v : α) : s x v ≤ p.size := (best x v).choose_spec.1
  have sm (x i j : α) (e : F i j) : s x i ≤ s x j := by
    apply maxs x j _ (bound x i)
    rcases fits x i with a|⟨w,g,t,b⟩
    · exact Or.inl a
    exact Or.inr ⟨w,g,Or.inr (t.elim (fun f => f.symm ▸ e) (fun f => h.trans _ _ _ f e)),b⟩
  have atHit (x y : α) (g : hit M p q P F x y) : s x y = p.pos y + 1 := by
    refine Nat.le_antisymm ?_ (maxs x y _ (p.bound y) (Or.inr ⟨y,g,Or.inl rfl,rfl⟩))
    rcases fits x y with a|⟨w,_,t,b⟩
    · omega
    rcases t with rfl|e
    · omega
    have := h.hp _ _ e
    omega
  have ss (x y : α) (_ : S x) (_ : ¬win M p y) (_ : edge M P x y)
      (_ : pre q x y) (l : 0 < s x y) : F x y := by
    obtain ⟨w,g,t,_⟩ := (fits x y).resolve_left (Nat.ne_of_gt l)
    exact t.elim (fun f => f ▸ g.2.2.2) (fun f => h.trans _ _ _ g.2.2.2 f)
  obtain ⟨D,ex,g,coll⟩ := transfer h S s (p.size+1) (fun x v => Nat.lt_succ_of_le (bound x v))
    sm (fun x y _ u => by rw [atHit x y u]; omega) ss
  refine ⟨D,ex,g,?_⟩
  intro x z y dx dz l
  obtain ⟨v,_,ge,bad⟩ := coll x z y dx dz l
  have exy := atHit x y (g x y dx).2
  have ezy := atHit z y (g z y dz).2
  have lt := bad.resolve_left (fun ne => ne (exy.trans ezy.symm))
  obtain ⟨w,u,t,e⟩ := (fits z v).resolve_left (by omega)
  have no : ¬hit M p q P F x w := fun hit' =>
    Nat.not_lt_of_ge (maxs x v _ (bound z v) (Or.inr ⟨w,hit',t,e⟩)) lt
  have diff : p.pos y ≠ p.pos w := fun eq => no (p.inj eq ▸ (g x y dx).2)
  exact ⟨w,by omega,u,no⟩

end
end LinearMatroid.TreeCharges
