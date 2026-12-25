import LinearMatroid.Seal

/-! The second half of the forest certificate of SEAL.md section 2.

`Seal.noCross` shows that a decoded forest with the true degrees has no
edge crossing a block boundary. Here we show that such a forest is a
spanning tree of every block, so that its connected components are
exactly the blocks.

The core is `exists_rep`: an acyclic edge list on a duplicate-free
vertex list has (number of components) + (number of edges) =
(number of vertices). Components are counted as the fixed points of an
idempotent representative function which is constant exactly on the
reachability classes. -/
namespace LinearMatroid.SealForest
variable {α : Type}

/-- Undirected reachability: the reflexive, symmetric and transitive
closure of the edges of `F`. -/
inductive Reach (F : List (α × α)) : α → α → Prop
  | refl (x : α) : Reach F x x
  | edge {e : α × α} : e ∈ F → Reach F e.1 e.2
  | symm {x y : α} : Reach F x y → Reach F y x
  | trans {x y z : α} : Reach F x y → Reach F y z → Reach F x z

/-- An edge list is acyclic if no edge joins two vertices which the
later edges already connect. In particular there are no loops and no
parallel edges, in either orientation. -/
def Acyclic : List (α × α) → Prop
  | [] => True
  | e :: F => ¬ Reach F e.1 e.2 ∧ Acyclic F

theorem Reach.mono {F G : List (α × α)} (h : ∀ e ∈ F, e ∈ G) {x y : α}
    (r : Reach F x y) : Reach G x y := by
  induction r with
  | refl x => exact .refl x
  | edge m => exact .edge (h _ m)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- Adding one edge merges at most the two classes of its endpoints. -/
theorem reach_cons_iff {e : α × α} {F : List (α × α)} {x y : α} :
    Reach (e :: F) x y ↔
      Reach F x y ∨ (Reach F x e.1 ∧ Reach F e.2 y) ∨
        (Reach F x e.2 ∧ Reach F e.1 y) := by
  have up {a b : α} (r : Reach F a b) : Reach (e :: F) a b :=
    r.mono (fun _ m => List.mem_cons_of_mem _ m)
  have self : Reach (e :: F) e.1 e.2 := .edge List.mem_cons_self
  constructor
  · intro r
    induction r with
    | refl x => exact .inl (.refl x)
    | edge m =>
      rcases List.mem_cons.mp m with rfl | m
      · exact .inr (.inl ⟨.refl _, .refl _⟩)
      · exact .inl (.edge m)
    | symm _ ih =>
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl h.symm
      · exact .inr (.inr ⟨h2.symm, h1.symm⟩)
      · exact .inr (.inl ⟨h2.symm, h1.symm⟩)
    | trans _ _ ih1 ih2 =>
      rcases ih1 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases ih2 with k | ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact .inl (h.trans k)
      · exact .inr (.inl ⟨h.trans k1, k2⟩)
      · exact .inr (.inr ⟨h.trans k1, k2⟩)
      · exact .inr (.inl ⟨h1, h2.trans k⟩)
      · exact .inr (.inl ⟨h1, k2⟩)
      · exact .inl (h1.trans k2)
      · exact .inr (.inr ⟨h1, h2.trans k⟩)
      · exact .inl (h1.trans k2)
      · exact .inr (.inr ⟨h1, k2⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact up h
    · exact ((up h1).trans self).trans (up h2)
    · exact ((up h1).trans self.symm).trans (up h2)

theorem length_le_one_of {l : List α} (nd : l.Nodup)
    (h : ∀ a ∈ l, ∀ b ∈ l, a = b) : l.length ≤ 1 := by
  match l, nd, h with
  | [], _, _ => simp
  | [_], _, _ => simp
  | a :: b :: t, nd, h =>
    have := h a (by simp) b (by simp)
    subst this
    simp at nd

theorem eq_of_length_le_one {l : List α} (h : l.length ≤ 1)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) : a = b := by
  match l, h, ha, hb with
  | [c], _, ha, hb =>
    simp only [List.mem_singleton] at ha hb
    rw [ha, hb]
  | _ :: _ :: _, h, _, _ =>
    simp only [List.length_cons] at h
    omega

/-- Removing one element with property `p` from a duplicate-free list
lowers the count of `p` by exactly one. -/
theorem countP_remove {V : List α} (nd : V.Nodup) (p q : α → Bool) (c : α)
    (hc : c ∈ V) (pc : p c = true)
    (hq : ∀ x, q x = true ↔ (p x = true ∧ x ≠ c)) :
    V.countP q + 1 = V.countP p := by
  induction V with
  | nil => simp at hc
  | cons v vs ih =>
    obtain ⟨nv, nd'⟩ := List.nodup_cons.mp nd
    rw [List.countP_cons, List.countP_cons]
    by_cases e : v = c
    · subst e
      have same : vs.countP q = vs.countP p :=
        List.countP_congr (fun x hx => by
          rw [hq]
          exact ⟨fun h => h.1, fun h => ⟨h, fun e => nv (e ▸ hx)⟩⟩)
      have qv : q v = false := by
        cases h : q v
        · rfl
        · exact absurd rfl ((hq v).mp h).2
      rw [qv, pc, same]
      simp
    · have m : c ∈ vs := by
        rcases List.mem_cons.mp hc with h | h
        · exact absurd h.symm e
        · exact h
      have := ih nd' m
      have qv : q v = p v :=
        Bool.eq_iff_iff.mpr (by rw [hq]; exact ⟨fun h => h.1, fun h => ⟨h, e⟩⟩)
      rw [qv]
      omega

/-- Components plus edges equals vertices, for acyclic graphs.

There is an idempotent choice of representatives `rep`, equal on two
vertices exactly when they are reachable from one another. The
representatives in `V` are the fixed points of `rep` in `V`, one for
each component, and their number plus the number of edges is the
number of vertices. -/
theorem exists_rep [DecidableEq α] (V : List α) (nd : V.Nodup)
    (F : List (α × α)) (ends : ∀ e ∈ F, e.1 ∈ V ∧ e.2 ∈ V)
    (ac : Acyclic F) :
    ∃ rep : α → α, (∀ x y, Reach F x y ↔ rep x = rep y) ∧
      (∀ x, rep (rep x) = rep x) ∧ (∀ x ∈ V, rep x ∈ V) ∧
      V.countP (fun x => decide (rep x = x)) + F.length = V.length := by
  induction F with
  | nil =>
    refine ⟨id, ?_, fun _ => rfl, fun _ h => h, ?_⟩
    · intro x y
      constructor
      · intro r
        induction r with
        | refl => rfl
        | edge m => cases m
        | symm _ ih => exact ih.symm
        | trans _ _ a b => exact a.trans b
      · intro h
        cases (h : x = y)
        exact .refl _
    · simp
  | cons e F ih =>
    obtain ⟨hne, ac'⟩ := ac
    obtain ⟨rep, hr, idem, inV, cnt⟩ :=
      ih (fun e h => ends e (List.mem_cons_of_mem _ h)) ac'
    have hab : rep e.1 ≠ rep e.2 := fun h => hne ((hr _ _).mpr h)
    have he := ends e List.mem_cons_self
    refine ⟨fun x => if rep x = rep e.1 then rep e.2 else rep x,
      ?_, ?_, ?_, ?_⟩
    · intro x y
      rw [reach_cons_iff, hr, hr, hr, hr, hr]
      show _ ↔ (if rep x = rep e.1 then rep e.2 else rep x)
        = (if rep y = rep e.1 then rep e.2 else rep y)
      by_cases hx : rep x = rep e.1 <;> by_cases hy : rep y = rep e.1
      · rw [ite_eq_left hx, ite_eq_left hy]
        exact ⟨fun _ => rfl, fun _ => .inl (hx.trans hy.symm)⟩
      · rw [ite_eq_left hx, ite_eq_right hy]
        constructor
        · rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
          · exact absurd (h.symm.trans hx) hy
          · exact h
          · exact absurd (hx.symm.trans h) hab
        · exact fun h => .inr (.inl ⟨hx, h⟩)
      · rw [ite_eq_right hx, ite_eq_left hy]
        constructor
        · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
          · exact absurd (h.trans hy) hx
          · exact absurd h hx
          · exact h
        · exact fun h => .inr (.inr ⟨h, hy.symm⟩)
      · rw [ite_eq_right hx, ite_eq_right hy]
        constructor
        · rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
          · exact h
          · exact absurd h hx
          · exact absurd h.symm hy
        · exact .inl
    · intro x
      show (if rep (if rep x = rep e.1 then rep e.2 else rep x) = rep e.1
        then rep e.2 else rep (if rep x = rep e.1 then rep e.2 else rep x))
        = (if rep x = rep e.1 then rep e.2 else rep x)
      by_cases hx : rep x = rep e.1
      · rw [ite_eq_left hx, idem, ite_eq_right (Ne.symm hab)]
      · rw [ite_eq_right hx, idem, ite_eq_right hx]
    · intro x m
      show (if rep x = rep e.1 then rep e.2 else rep x) ∈ V
      split
      · exact inV _ he.2
      · exact inV _ m
    · have key := countP_remove nd (fun x => decide (rep x = x))
        (fun x => decide ((if rep x = rep e.1 then rep e.2 else rep x) = x))
        (rep e.1) (inV _ he.1) (by simp [idem]) (by
          intro x
          simp only [decide_eq_true_eq]
          by_cases hx : rep x = rep e.1
          · rw [ite_eq_left hx]
            constructor
            · intro h
              subst h
              exact absurd ((idem _).symm.trans hx).symm hab
            · rintro ⟨h, n⟩
              exact absurd (h.symm.trans hx) n
          · rw [ite_eq_right hx]
            constructor
            · intro h
              refine ⟨h, fun n => hx ?_⟩
              rw [n, idem]
            · exact fun h => h.1)
      simp only [List.length_cons]
      omega

/-- An acyclic graph on `v` vertices with `v - 1` edges is connected.

Deviation from the requested shape: the hypothesis `V ≠ []` is omitted
since it follows from `F.length + 1 = V.length`. -/
theorem forest_connected [DecidableEq α] (V : List α) (nd : V.Nodup)
    (F : List (α × α)) (ends : ∀ e ∈ F, e.1 ∈ V ∧ e.2 ∈ V)
    (ac : Acyclic F) (count : F.length + 1 = V.length) :
    ∀ x ∈ V, ∀ y ∈ V, Reach F x y := by
  obtain ⟨rep, hr, idem, inV, cnt⟩ := exists_rep V nd F ends ac
  intro x hx y hy
  rw [hr]
  rw [List.countP_eq_length_filter] at cnt
  have fx {z : α} (hz : z ∈ V) :
      rep z ∈ V.filter (fun x => decide (rep x = x)) :=
    List.mem_filter.mpr ⟨inV z hz, by simp [idem]⟩
  exact eq_of_length_le_one (by omega) (fx hx) (fx hy)

/-- A connected acyclic graph on `v ≥ 1` vertices has `v - 1` edges. -/
theorem tree_edges [DecidableEq α] (V : List α) (nd : V.Nodup)
    (nonempty : V ≠ []) (F : List (α × α))
    (ends : ∀ e ∈ F, e.1 ∈ V ∧ e.2 ∈ V) (ac : Acyclic F)
    (connected : ∀ x ∈ V, ∀ y ∈ V, Reach F x y) :
    F.length + 1 = V.length := by
  obtain ⟨rep, hr, idem, inV, cnt⟩ := exists_rep V nd F ends ac
  rw [List.countP_eq_length_filter] at cnt
  have le : (V.filter (fun x => decide (rep x = x))).length ≤ 1 := by
    apply length_le_one_of (List.Pairwise.filter _ nd)
    intro a ha b hb
    obtain ⟨ha, pa⟩ := List.mem_filter.mp ha
    obtain ⟨hb, pb⟩ := List.mem_filter.mp hb
    simp only [decide_eq_true_eq] at pa pb
    have := (hr a b).mp (connected a ha b hb)
    rw [pa, pb] at this
    exact this
  have ge : 0 < (V.filter (fun x => decide (rep x = x))).length := by
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil V nonempty
    exact List.length_pos_of_mem
      (List.mem_filter.mpr ⟨inV v hv, by simp [idem]⟩)
  omega

theorem Acyclic.filter (p : α × α → Bool) :
    ∀ {F : List (α × α)}, Acyclic F → Acyclic (F.filter p)
  | [], _ => trivial
  | e :: F, ⟨h, ac⟩ => by
    rw [List.filter_cons]
    split
    · exact ⟨fun r => h (r.mono (fun _ m => (List.mem_filter.mp m).1)),
        ac.filter p⟩
    · exact ac.filter p

/-- Reachability over internal edges stays inside a block. -/
theorem reach_internal (block : α → Nat) {F : List (α × α)}
    (internal : ∀ e ∈ F, block e.1 = block e.2) {x y : α}
    (r : Reach F x y) : block x = block y := by
  induction r with
  | refl => rfl
  | edge m => exact internal _ m
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b

/-- Reachability over internal edges uses only the edges of the block. -/
theorem reach_filter (block : α → Nat) {F : List (α × α)}
    (internal : ∀ e ∈ F, block e.1 = block e.2) {x y : α}
    (r : Reach F x y) {k : Nat} (hx : block x = k) :
    Reach (F.filter (fun e => decide (block e.1 = k))) x y := by
  induction r with
  | refl => exact .refl _
  | edge m => exact .edge (List.mem_filter.mpr ⟨m, by simpa using hx⟩)
  | symm r ih =>
    exact (ih ((reach_internal block internal r).trans hx)).symm
  | trans r _ ih1 ih2 =>
    exact (ih1 hx).trans
      (ih2 ((reach_internal block internal r).symm.trans hx))

/-- The components of any decoded forest are exactly the blocks.

`E` is the true forest: acyclic, internal, and connecting every block
of `V`. `F` is any acyclic edge list with the same multiset of first
endpoints and the same multiset of second endpoints, all of whose edges
are ordered by block number. Then two vertices of `V` are joined by `F`
exactly when they lie in the same block. -/
theorem blocks_recovered [DecidableEq α] (block : α → Nat) (V : List α)
    (nd : V.Nodup) (E F : List (α × α))
    (endsE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V)
    (endsF : ∀ e ∈ F, e.1 ∈ V ∧ e.2 ∈ V)
    (internal : ∀ e ∈ E, block e.1 = block e.2)
    (ordered : ∀ e ∈ F, block e.1 ≤ block e.2)
    (left : (F.map Prod.fst).Perm (E.map Prod.fst))
    (right : (F.map Prod.snd).Perm (E.map Prod.snd))
    (acyclicE : Acyclic E)
    (spans : ∀ x ∈ V, ∀ y ∈ V, block x = block y → Reach E x y)
    (acyclicF : Acyclic F) :
    ∀ x ∈ V, ∀ y ∈ V, (Reach F x y ↔ block x = block y) := by
  have intF := Seal.noCross block E F internal ordered left right
  intro x hx y hy
  constructor
  · exact reach_internal block intF
  · intro hxy
    let p : α × α → Bool := fun e => decide (block e.1 = block x)
    let pv : α → Bool := fun v => decide (block v = block x)
    have endsk : ∀ G : List (α × α), (∀ e ∈ G, e.1 ∈ V ∧ e.2 ∈ V) →
        (∀ e ∈ G, block e.1 = block e.2) →
        ∀ e ∈ G.filter p, e.1 ∈ V.filter pv ∧ e.2 ∈ V.filter pv := by
      intro G eg ig e m
      obtain ⟨m, pe⟩ := List.mem_filter.mp m
      have pe : block e.1 = block x := by simpa [p] using pe
      exact ⟨List.mem_filter.mpr ⟨(eg e m).1, by simpa [pv] using pe⟩,
        List.mem_filter.mpr ⟨(eg e m).2,
          by simpa [pv] using (ig e m).symm.trans pe⟩⟩
    have ndk : (V.filter pv).Nodup := List.Pairwise.filter _ nd
    have xk : x ∈ V.filter pv := List.mem_filter.mpr ⟨hx, by simp [pv]⟩
    have yk : y ∈ V.filter pv :=
      List.mem_filter.mpr ⟨hy, by simp [pv, hxy]⟩
    have lenE : (E.filter p).length + 1 = (V.filter pv).length :=
      tree_edges _ ndk (List.ne_nil_of_mem xk) _ (endsk E endsE internal)
        (acyclicE.filter p) (by
          intro a ha b hb
          obtain ⟨ha, pa⟩ := List.mem_filter.mp ha
          obtain ⟨hb, pb⟩ := List.mem_filter.mp hb
          have pa : block a = block x := by simpa [pv] using pa
          have pb : block b = block x := by simpa [pv] using pb
          exact reach_filter block internal
            (spans a ha b hb (pa.trans pb.symm)) pa)
    have lenEF : (F.filter p).length = (E.filter p).length := by
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      have := left.countP_eq pv
      rw [List.countP_map, List.countP_map] at this
      exact this
    exact (forest_connected _ ndk _ (endsk F endsF intF)
      (acyclicF.filter p) (by omega) x xk y yk).mono
      (fun _ m => (List.mem_filter.mp m).1)

end LinearMatroid.SealForest
