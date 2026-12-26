import LinearMatroid.PriceRoutes

/-! A one-sided tree cut invariant through adaptive masked completions.
See ROUTE_BARRIER.md. -/
namespace LinearMatroid.RouteBarrier
variable {Y X : Type}

structure Round (E : Y → X → Prop) (b : X → Nat) where
  row : Y → Prop
  col : X → Prop
  f : Y → X
  q : X → X
  att : ∀ x, col x → ∃ y, row y ∧ E y x ∧ f y = q x
  high : ∀ y, row y → ∀ x, E y x → col x → b (f y) ≤ b (q x)
  fix : ∀ y, row y → q (f y) = f y
  valid : ∀ y, row y → E y (f y) ∧ col (f y)
  least : ∀ y, row y → ∀ x, E y x → col x → b (f y) ≤ b x

variable {E : Y → X → Prop} {b : X → Nat} (r : Round E b)

inductive Walk : X → X → Prop
  | start {u} : r.col u → Walk u u
  | step {u y v} : Walk u (r.f y) → r.row y → E y v → r.col v → Walk u v

  | back {u x} : Walk u x → Walk u (r.q x)

variable {r}

theorem join {u v w : X} (p : Walk r u v) (q : Walk r v w) : Walk r u w := by
  induction q with
  | start => exact p
  | back _ ih => exact .back ih
  | step _ h e c ih => exact .step ih h e c

theorem last {u v : X} (p : Walk r u v) : r.col v := by
  induction p with
  | start c => exact c
  | step _ _ _ c _ => exact c
  | back _ ih =>
    obtain ⟨i, hi, _, eq⟩ := r.att _ ih
    rw [← eq]
    exact (r.valid _ hi).2

/-- This walk yields exactly the price completion on active rows
and columns, given an attained maximum q for each active column. -/
theorem equivalent {y x} (hy : r.row y) (hx : r.col x) :
    Walk r (r.f y) x ↔
      PriceRoutes.Path (fun i j => r.row i ∧ E i j ∧ r.col j) r.f r.q (r.f y) (r.q x) := by
  constructor
  · intro p
    clear hx
    induction p with
    | start => exact .step (y := y) ⟨hy, (r.valid _ hy).1, (r.valid _ hy).2⟩
    | @step z _ _ hz e c ih =>
      rw [r.fix z hz] at ih
      exact .join ih (.step (y := z) ⟨hz, e, c⟩)
    | back w ih =>
      obtain ⟨i, hi, _, eq⟩ := r.att _ (last w)
      rw [← eq, r.fix _ hi]
      rw [eq]
      exact ih
  · intro p
    have lift : ∀ {u v}, PriceRoutes.Path (fun i j => r.row i ∧ E i j ∧ r.col j)
        r.f r.q u v → Walk r (r.f y) u → Walk r (r.f y) v := by
      intro u v path w
      induction path with
      | stay => exact w
      | step e => exact .back (.step w e.1 e.2.1 e.2.2)
      | join _ _ l k => exact k (l w)
    obtain ⟨i, hi, e, eq⟩ := r.att _ hx
    have w := lift p (.start (r.valid _ hy).2)
    rw [← eq] at w
    exact .step w hi e hx

abbrev Rel (X : Type) := X → X → Prop

def extend (W D : Rel X) : Rel X := fun u x => ∃ z, W u z ∧ D z x

def next (r : Round E b) (y : Y) (x : X) := E y x ∨ (r.row y ∧ Walk r (r.f y) x)

structure Cut (Y X : Type) where
  inside : Y → Prop
  right : X → Prop
  parent : X → Prop
  sub : ∀ x, right x → parent x

variable (c : Cut Y X)

def safe (E : Y → X → Prop) (ws : List (Rel X)) :=
  (∀ y x, c.inside y → E y x → c.right x) ∧
  (∀ y x, ¬c.inside y → E y x → c.right x →
    ∃ W ∈ ws, (∃ u, c.right u ∧ W u x) ∧
      ∀ u v, c.parent u → W u v → E y v)

def protectedRound (r : Round E b) (ws : List (Rel X)) :=
  ∀ W ∈ ws, ∀ u x, c.right u → W u x → c.right x → r.col x →
    ∃ v z, c.parent v ∧ W v z ∧ r.col z ∧ ∀ t, c.right t → b z < b t

theorem advance {ws : List (Rel X)} (old : safe c E ws) (ok : protectedRound c r ws) :
    safe c (next r) (ws ++ ws.map (fun W => extend W (Walk r))) := by
  classical
  have low : ∀ y x, r.row y → ¬c.inside y → E y x → c.right x → r.col x →
      ∀ t, c.right t → b (r.f y) < b t := by
    intro y x hy out e h hx t ht
    obtain ⟨W,m,⟨u,hu,w⟩,all⟩ := old.2 y _ out e h
    obtain ⟨v,z,hv,wz,hz,lt⟩ := ok W m u _ hu w h hx
    exact Nat.lt_of_le_of_lt (r.least _ hy _ (all _ _ hv wz) hz) (lt _ ht)
  have inward : ∀ y, r.row y → c.right (r.f y) → c.inside y := by
    intro y hy h
    apply Classical.byContradiction
    intro out
    exact Nat.lt_irrefl _ (low y _ hy out (r.valid _ hy).1 h (r.valid _ hy).2 _ h)
  have inner : ∀ y x, r.row y → c.inside y → Walk r (r.f y) x →
      c.right x ∧ ∃ z, r.row z ∧ c.inside z ∧ E z x := by
    intro y x hy inside w
    induction w with
    | start => exact ⟨old.1 _ _ inside (r.valid _ hy).1, y, hy, inside, (r.valid _ hy).1⟩
    | @step z _ _ hz e _ ih =>
      have i := inward z hz ih.1
      exact ⟨old.1 _ _ i e, z, hz, i, e⟩
    | back p ih =>
      obtain ⟨z,hz,e,eq⟩ := r.att _ (last p)
      obtain ⟨i,hi,ii,ei⟩ := ih.2
      have iz : c.inside z := by
        apply Classical.byContradiction
        intro out
        have lt := low _ _ hz out e ih.1 (last p) _ (old.1 _ _ ii (r.valid _ hi).1)
        rw [eq] at lt
        exact Nat.not_le_of_lt lt (r.high _ hi _ ei (last p))
      rw [← eq]
      exact ⟨old.1 _ _ iz (r.valid _ hz).1, z, hz, iz, (r.valid _ hz).1⟩
  constructor
  · rintro y x i (e|⟨hy,w⟩)
    · exact old.1 _ _ i e
    · exact (inner _ _ hy i w).1
  intro y x out e h
  rcases e with e|⟨hy,p⟩
  · obtain ⟨W,m,t⟩ := old.2 _ _ out e h
    exact ⟨W,List.mem_append_left _ m,t.1,fun u v a w => .inl (t.2 u v a w)⟩
  have claim : ∀ {x}, Walk r (r.f y) x → c.right x →
      ∃ W ∈ ws, (∃ u, c.right u ∧ extend W (Walk r) u x) ∧
        ∀ u v, c.parent u → extend W (Walk r) u v → Walk r (r.f y) v := by
    intro x w hx
    induction w with
    | start => exact False.elim (out (inward _ hy hx))
    | @step z v path hz edge hv ih =>
      by_cases i : c.inside z
      · obtain ⟨W,m,⟨u,hu,t,d,l⟩,all⟩ := ih (old.1 _ _ i (r.valid _ hz).1)
        exact ⟨W,m,⟨u,hu,t,d,.step l hz edge hv⟩,all⟩
      · obtain ⟨W,m,⟨u,hu,d⟩,all⟩ := old.2 z _ i edge hx
        refine ⟨W,m,⟨u,hu,v,d,.start hv⟩,?_⟩
        rintro a b ha ⟨t,dt,l⟩
        have first : r.col t := by
          clear dt
          induction l with
          | start ht => exact ht
          | step _ _ _ _ k | back _ k => exact k
        exact join (.step path hz (all a t ha dt) first) l
    | back path ih =>
      obtain ⟨z,hz,ez,eq⟩ := r.att _ (last path)
      have i := inward _ hz (eq.symm ▸ hx)
      obtain ⟨W,m,⟨u,hu,t,d,l⟩,all⟩ := ih (old.1 _ _ i ez)
      exact ⟨W,m,⟨u,hu,t,d,.back l⟩,all⟩
  obtain ⟨W,m,w,all⟩ := claim p h
  exact ⟨_,List.mem_append_right _ (List.mem_map_of_mem m),w,
    fun u v a d => .inr ⟨hy,all u v a d⟩⟩

end LinearMatroid.RouteBarrier

namespace LinearMatroid.RouteBarrier
variable {Y X : Type}

/-- Each word gives a monotone yes/no test on subtrees. Charge a
right-only child when a uniform path turns right there. The opposite
turn loses the test permanently, so the total charge is at most one
per leaf on average. Counts are unnormalised. -/
inductive Toll : Nat → Bool → Nat → Prop
  | leaf (v : Bool) : Toll 1 v 0
  | none {n a b} : Toll n false a → Toll n false b → Toll (2*n) false (a+b)
  | fork {n a b} {l r : Bool} : Toll n l a → Toll n r b →
    Toll (2*n) true (a+b+if !l && r then n else 0)

theorem tollBound {n a v} (p : Toll n v a) : a ≤ if v then n else 0 := by
  induction p with
  | leaf v => omega
  | none _ _ i j => simp_all
  | @fork _ _ _ l r _ _ i j =>
    cases l <;> cases r <;> simp_all <;> omega

theorem initial (c : Cut Y X) (E : Y → X → Prop)
    (inside : ∀ y x, c.inside y → E y x → c.right x)
    (outside : ∀ y x, ¬c.inside y → E y x → c.right x →
      ∀ z, c.parent z → E y z) : safe c E [Eq] := by
  refine ⟨inside, ?_⟩
  intro y x out e h
  refine ⟨Eq, by simp, ⟨x,h,rfl⟩,?_⟩
  rintro u v hu rfl
  exact outside _ _ out e h u hu

end LinearMatroid.RouteBarrier
