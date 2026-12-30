import LinearMatroid.InversionMatch

/-! Three triangular partial matchings on a common bipartite graph.
Pairwise alternating paths provide three coordinates for each row. -/
namespace LinearMatroid.TripleSwitch
open InversionMatch Classical
variable {α β : Type} {G : α → β → Prop}

structure Plan (G : α → β → Prop) where
  p : Order α
  uses : α → β → Prop
  edge : ∀ {x y}, uses x y → G x y
  single : ∀ {x y z}, uses x y → uses x z → y = z
  last : ∀ {x y z}, uses x y → G z y → z ≠ x → p.pos z < p.pos x

variable {A B C : Plan G} {x y z : α}

theorem inject {i : β} (a : A.uses x i) (b : A.uses y i) : x = y := by
  apply Classical.byContradiction
  intro ne
  exact Nat.lt_asymm (A.last a (A.edge b) (Ne.symm ne)) (A.last b (A.edge a) ne)

def diff (A B : Plan G) (x : α) :=
  ∃ i j, A.uses x i ∧ B.uses x j ∧ i ≠ j

def step (A B : Plan G) (x y : α) :=
  x ≠ y ∧ ∃ i, A.uses x i ∧ B.uses y i

theorem move (h : step A B x y) :
    A.p.pos y < A.p.pos x ∧ B.p.pos x < B.p.pos y := by
  obtain ⟨ne,i,a,b⟩ := h
  exact ⟨A.last a (B.edge b) ne.symm,B.last b (A.edge a) ne⟩

theorem prev (a : step A B x z) (b : step A B y z) : x = y := by
  obtain ⟨_,i,u,v⟩ := a
  obtain ⟨_,j,w,t⟩ := b
  obtain rfl := B.single v t
  exact inject u w

def exit (A B : Plan G) (x : α) (t : Sum α β) :=
  match t with
  | .inl y => y = x ∧ ¬ ∃ i, A.uses x i
  | .inr i => A.uses x i ∧ ¬ ∃ y, B.uses y i

inductive Trail (A B : Plan G) : α → Sum α β → Prop
  | stop {x t} : exit A B x t → Trail A B x t
  | more {x y t} : step A B x y → Trail A B y t → Trail A B x t

theorem finish (h : diff A B x) : ∃ t, Trail A B x t := by
  obtain ⟨i,j,a,b,ne⟩ := h
  suffices ∀ k y l, A.p.pos y < k → B.uses y l → ¬A.uses y l → ∃ t, Trail A B y t from
    this _ x j (A.p.bound x) b (fun e => ne (A.single a e))
  intro k
  induction k with
  | zero => intro y l lt; omega
  | succ k ih =>
    intro y l lt d e
    by_cases u : ∃ r, A.uses y r
    · obtain ⟨r,f⟩ := u
      by_cases v : ∃ z, B.uses z r
      · obtain ⟨z,g⟩ := v
        have nz : y ≠ z := by
          intro eq; subst z; exact e ((B.single g d) ▸ f)
        have st : step A B y z := ⟨nz,r,f,g⟩
        have := (move st).1
        obtain ⟨t,w⟩ := ih z r (by omega) g (fun h => nz (inject f h))
        exact ⟨t,.more st w⟩
      · exact ⟨.inr r,.stop ⟨f,v⟩⟩
    · exact ⟨.inl y,.stop ⟨rfl,u⟩⟩

inductive Reach (A B : Plan G) : α → α → Prop
  | refl (x : α) : Reach A B x x
  | more {x y z : α} : step A B x y → Reach A B y z → Reach A B x z

theorem back (s : step A B x y) (a : Reach A B z y) :
    z = y ∨ Reach A B z x := by
  induction a generalizing x with
  | refl => exact .inl rfl
  | more e _ ih =>
    rcases ih s with rfl | h
    · obtain rfl := prev e s
      exact .inr (.refl _)
    · exact .inr (.more e h)

theorem behind {t} (a : Trail A B x t) (b : exit A B y t) : Reach A B x y := by
  induction a with
  | @stop i u e =>
    have : i = y := by
      cases u with
      | inl w => exact e.1.symm.trans b.1
      | inr j => exact inject e.1 b.1
    exact this ▸ Reach.refl i
  | more s _ ih => exact .more s (ih b)

theorem chain {t} (a : Trail A B x t) (b : Trail A B y t) :
    Reach A B x y ∨ Reach A B y x := by
  induction a generalizing y with
  | stop e => exact .inr (behind b e)
  | more s _ ih =>
    rcases ih b with h|h
    · exact .inl (.more s h)
    · rcases back s h with rfl|r
      · exact .inl (.more s (.refl _))
      · exact .inr r

theorem desc (a : Reach A B x y) :
    x = y ∨ A.p.pos y < A.p.pos x ∧ B.p.pos x < B.p.pos y := by
  induction a with
  | refl => exact .inl rfl
  | more s _ ih =>
    have := move s
    rcases ih with rfl|h <;> right <;> omega

theorem triple {u v w}
    (a : Trail A B x u) (b : Trail A C x v) (c : Trail B C x w)
    (d : Trail A B y u) (e : Trail A C y v) (f : Trail B C y w) : x = y := by
  apply Classical.byContradiction
  intro ne
  have opp : ∀ {P Q : Plan G} {t}, Trail P Q x t → Trail P Q y t →
      (P.p.pos y < P.p.pos x ∧ Q.p.pos x < Q.p.pos y) ∨
      (P.p.pos x < P.p.pos y ∧ Q.p.pos y < Q.p.pos x) := by
    intro P Q t r s
    rcases chain r s with h|h
    · exact .inl ((desc h).resolve_left ne)
    · exact .inr ((desc h).resolve_left (Ne.symm ne))
  have := opp a d
  have := opp b e
  have := opp c f
  omega

def holes (P Q : Plan G) (ts : List (Sum α β)) :=
  (∀ x, (¬∃ i, P.uses x i) → Sum.inl x ∈ ts) ∧
  (∀ i, (¬∃ x, Q.uses x i) → Sum.inr i ∈ ts)

theorem terminal {t} (a : Trail A B x t) (ts : List (Sum α β))
    (h : holes A B ts) : t ∈ ts := by
  induction a with
  | @stop i u e =>
    cases u with
    | inl w => exact e.1.symm ▸ h.1 i e.2
    | inr j => exact h.2 j e.2
  | more _ _ ih => exact ih

def product {γ δ : Type} (xs : List γ) (ys : List δ) :=
  xs.flatMap fun x => ys.map (fun y => (x,y))

theorem memProduct {γ δ : Type} {xs : List γ} {ys : List δ} {i : γ} {j : δ}
    (a : i ∈ xs) (b : j ∈ ys) : (i,j) ∈ product xs ys :=
  List.mem_flatMap.mpr ⟨i,a,List.mem_map.mpr ⟨j,b,rfl⟩⟩

theorem prodLength {γ δ : Type} (xs : List γ) (ys : List δ) :
    (product xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [product]
  | cons i xs ih => simp [product] at *; rw [ih,Nat.succ_mul,Nat.add_comm]

theorem volume (xs : List α) (nd : xs.Nodup)
    (d : ∀ i ∈ xs, diff A B i ∧ diff A C i ∧ diff B C i)
    (u v w : List (Sum α β)) (hu : holes A B u) (hv : holes A C v) (hw : holes B C w) :
    xs.length ≤ u.length * (v.length * w.length) := by
  let space := product u (product v w)
  let ok := fun (i : α) (t : (Sum α β) × (Sum α β) × (Sum α β)) =>
    Trail A B i t.1 ∧ Trail A C i t.2.1 ∧ Trail B C i t.2.2
  have embed : ∃ ys : List ((Sum α β) × (Sum α β) × (Sum α β)), ys.Nodup ∧ ys ⊆ space ∧ xs.length = ys.length ∧
      ∀ t ∈ ys, ∃ i ∈ xs, ok i t := by
    induction xs with
    | nil => exact ⟨[],by simp [List.nil_subset]⟩
    | cons x xs ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      obtain ⟨ys,ny,sub,len,good⟩ := ih tail (fun i hi => d i (by simp [hi]))
      obtain ⟨a,b,c⟩ := d x (by simp)
      obtain ⟨i,r⟩ := finish a
      obtain ⟨j,s⟩ := finish b
      obtain ⟨k,t⟩ := finish c
      refine ⟨(i,j,k)::ys,List.nodup_cons.mpr ⟨?_,ny⟩,?_,by simp [len],?_⟩
      · intro h
        obtain ⟨z,hz,l,m,n⟩ := good _ h
        exact fresh ((triple r s t l m n).symm ▸ hz)
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|e
        · exact memProduct (terminal r u hu) (memProduct (terminal s v hv) (terminal t w hw))
        · exact sub e
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|e
        · exact ⟨x,by simp,r,s,t⟩
        · obtain ⟨z,hz,l⟩ := good _ e
          exact ⟨z,by simp [hz],l⟩
  obtain ⟨ys,ny,sub,len,_⟩ := embed
  rw [len]
  simpa [space,prodLength] using List.Nodup.length_le_of_subset ny sub

end LinearMatroid.TripleSwitch
