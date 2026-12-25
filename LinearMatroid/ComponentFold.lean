import LinearMatroid.SplitRun

/-!
# The component computation in the executable split client

Folding over edges preserves the vertex multiset, even for duplicate
labels. For cuts, each fold step adds exactly one equality constraint.
The statements about the actual executable include both final sorts
and do not require any rank axioms.
-/
namespace LinearMatroid.Runnable.ComponentFold

abbrev Groups := List (List Nat)
abbrev Edge := Nat × Nat

def constant (p : Nat → Bool) (gs : Groups) : Prop :=
  ∀ g ∈ gs, ∀ x ∈ g, ∀ y ∈ g, p x = p y

def touches (e : Edge) (g : List Nat) : Bool :=
  g.contains e.1 || g.contains e.2

def join (gs : Groups) (e : Edge) : Groups :=
  (gs.filter (touches e)).flatten :: gs.filter (fun g => !(touches e g))

def finish (gs : Groups) : Groups :=
  let sorted := gs.map (fun g => g.mergeSort (· ≤ ·))
  sorted.mergeSort (fun a b => a.headD 0 ≤ b.headD 0)

def groups (live : List Nat) (es : List Edge) : Groups :=
  finish (es.foldl join (live.map (fun x => [x])))

theorem join_perm (gs : Groups) (e : Edge) :
    (join gs e).flatten.Perm gs.flatten := by
  simpa only [join, List.flatten_cons, List.flatten_append] using
    (List.filter_append_perm (touches e) gs).flatten

theorem fold_perm (gs : Groups) (es : List Edge) :
    (es.foldl join gs).flatten.Perm gs.flatten := by
  induction es generalizing gs with
  | nil => exact .refl _
  | cons e es ih => exact (ih (join gs e)).trans (join_perm gs e)

theorem finish_perm (gs : Groups) : (finish gs).flatten.Perm gs.flatten := by
  unfold finish
  refine (List.mergeSort_perm _ _).flatten.trans ?_
  induction gs with
  | nil => exact .refl _
  | cons g gs ih =>
    simp only [List.map_cons, List.flatten_cons]
    exact (List.mergeSort_perm _ _).append ih

private theorem init_flat (live : List Nat) :
    (live.map (fun x => [x])).flatten = live := by
  induction live <;> simp_all

theorem groups_perm (live : List Nat) (es : List Edge) :
    (groups live es).flatten.Perm live := by
  unfold groups
  refine (finish_perm _).trans ((fold_perm _ _).trans ?_)
  rw [init_flat]

private theorem touches_iff (e : Edge) (g : List Nat) :
    touches e g = true ↔ e.1 ∈ g ∨ e.2 ∈ g := by
  simp [touches]

private theorem touched {gs : Groups} {x : Nat} {e : Edge}
    (hx : x ∈ gs.flatten) (endpt : x = e.1 ∨ x = e.2) :
    x ∈ (gs.filter (touches e)).flatten := by
  obtain ⟨g, hg, h⟩ := List.mem_flatten.mp hx
  refine List.mem_flatten.mpr ⟨g, List.mem_filter.mpr ⟨hg, (touches_iff _ _).mpr ?_⟩, h⟩
  rcases endpt with rfl | rfl
  · exact Or.inl h
  · exact Or.inr h

theorem join_constant (p : Nat → Bool) (gs : Groups) (e : Edge)
    (ha : e.1 ∈ gs.flatten) (hb : e.2 ∈ gs.flatten) :
    constant p (join gs e) ↔ constant p gs ∧ p e.1 = p e.2 := by
  constructor
  · intro h
    have merged := h _ List.mem_cons_self
    refine ⟨?_, merged _ (touched ha (Or.inl rfl)) _ (touched hb (Or.inr rfl))⟩
    intro g hg x hx y hy
    cases ht : touches e g with
    | false =>
      exact h g (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hg, by simp [ht]⟩)) x hx y hy
    | true =>
      have mem := List.mem_filter.mpr ⟨hg, ht⟩
      exact merged x (List.mem_flatten.mpr ⟨g, mem, hx⟩)
        y (List.mem_flatten.mpr ⟨g, mem, hy⟩)
  · rintro ⟨h, eq⟩
    have mono (x : Nat) (hx : x ∈ (gs.filter (touches e)).flatten) : p x = p e.1 := by
      obtain ⟨g, hg, xg⟩ := List.mem_flatten.mp hx
      obtain ⟨mem, ht⟩ := List.mem_filter.mp hg
      rcases (touches_iff e g).mp ht with a | b
      · exact h g mem x xg _ a
      · exact (h g mem x xg _ b).trans eq.symm
    intro g hg x hx y hy
    rcases List.mem_cons.mp hg with rfl | mem
    · exact (mono x hx).trans (mono y hy).symm
    · exact h g (List.mem_filter.mp mem).1 x hx y hy

theorem fold_constant (p : Nat → Bool) (gs : Groups) (es : List Edge)
    (ends : ∀ e ∈ es, e.1 ∈ gs.flatten ∧ e.2 ∈ gs.flatten) :
    constant p (es.foldl join gs) ↔ constant p gs ∧ ∀ e ∈ es, p e.1 = p e.2 := by
  induction es generalizing gs with
  | nil => simp
  | cons e es ih =>
    obtain ⟨h, rest⟩ := List.forall_mem_cons.mp ends
    have perm := join_perm gs e
    rw [List.foldl_cons, ih _ (by simpa only [perm.mem_iff] using rest),
      join_constant _ _ _ h.1 h.2, List.forall_mem_cons, and_assoc]

theorem finish_constant (p : Nat → Bool) (gs : Groups) :
    constant p (finish gs) ↔ constant p gs := by
  simp [constant, finish]

theorem groups_constant (live : List Nat) (es : List Edge) (p : Nat → Bool)
    (ends : ∀ e ∈ es, e.1 ∈ live ∧ e.2 ∈ live) :
    constant p (groups live es) ↔ ∀ e ∈ es, p e.1 = p e.2 := by
  rw [groups, finish_constant, fold_constant _ _ _ (by rwa [init_flat])]
  simp [constant]

def chosen (r : List Nat → Nat) (C live : List Nat) : List Nat :=
  live.foldl (fun b x => if r (b ++ C) < r (x :: (b ++ C)) then b ++ [x] else b) []

def links (r : List Nat → Nat) (C live basis : List Nat) : List Edge :=
  let full := r (basis ++ C)
  let outside := live.filter (fun y => !basis.contains y)
  outside.flatMap (fun y =>
    (basis.filter (fun x => r (y :: (basis.filter (· != x) ++ C)) == full)).map
      (fun x => (x, y)))

theorem chosen_subset (r : List Nat → Nat) (C live : List Nat) :
    chosen r C live ⊆ live := by
  suffices aux : ∀ b : List Nat, live.foldl
      (fun b x => if r (b ++ C) < r (x :: (b ++ C)) then b ++ [x] else b) b ⊆ b ++ live by
    simpa [chosen] using aux []
  induction live with
  | nil => simp
  | cons x xs ih =>
    intro b
    rw [List.foldl_cons]
    apply List.Subset.trans (ih _)
    split <;> simp [List.append_assoc]

theorem links_ends (r : List Nat → Nat) (C live : List Nat) :
    ∀ e ∈ links r C live (chosen r C live), e.1 ∈ live ∧ e.2 ∈ live := by
  intro e he
  obtain ⟨y, hy, he⟩ := List.mem_flatMap.mp he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  exact ⟨chosen_subset r C live (List.mem_filter.mp hx).1, (List.mem_filter.mp hy).1⟩

theorem components_eq (r : List Nat → Nat) (C live : List Nat) :
    components r C live = groups live (links r C live (chosen r C live)) := rfl

theorem components_perm (r : List Nat → Nat) (C live : List Nat) :
    (components r C live).flatten.Perm live :=
  groups_perm _ _

theorem components_constant (r : List Nat → Nat) (C live : List Nat) (p : Nat → Bool) :
    constant p (components r C live) ↔
      ∀ e ∈ links r C live (chosen r C live), p e.1 = p e.2 :=
  groups_constant _ _ p (links_ends r C live)

theorem mem_links (r : List Nat → Nat) (C live basis : List Nat) (x y : Nat) :
    (x, y) ∈ links r C live basis ↔
      y ∈ live ∧ y ∉ basis ∧ x ∈ basis ∧
      r (y :: (basis.filter (· != x) ++ C)) = r (basis ++ C) := by
  simp [links, and_assoc]
  grind

private theorem fold_nonempty (gs : Groups) (es : List Edge)
    (ends : ∀ e ∈ es, e.1 ∈ gs.flatten ∧ e.2 ∈ gs.flatten) (init : [] ∉ gs) :
    [] ∉ es.foldl join gs := by
  induction es generalizing gs with
  | nil => exact init
  | cons e es ih =>
    obtain ⟨h, rest⟩ := List.forall_mem_cons.mp ends
    have perm := join_perm gs e
    apply ih (join gs e) (by simpa only [perm.mem_iff] using rest)
    intro mem
    rcases List.mem_cons.mp mem with eq | kept
    · have hit := touched (e := e) h.1 (Or.inl rfl)
      rw [← eq] at hit
      contradiction
    · exact init (List.mem_filter.mp kept).1

theorem components_nonempty (r : List Nat → Nat) (C live : List Nat) :
    [] ∉ components r C live := by
  rw [components_eq, groups, finish]
  intro mem
  obtain ⟨g, hg, sort⟩ := List.mem_map.mp (List.mem_mergeSort.mp mem)
  have nil : g = [] := by
    have h := List.mergeSort_perm g (fun a b => decide (a ≤ b))
    rw [sort] at h
    exact List.eq_nil_of_length_eq_zero h.length_eq.symm
  subst g
  exact fold_nonempty _ _ (by rw [init_flat]; exact links_ends r C live) (by simp) hg

end LinearMatroid.Runnable.ComponentFold
