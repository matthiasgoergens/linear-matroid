import LinearMatroid.CellStars

/-! Pack new covers between nested ideals of one greedy cell. -/
namespace LinearMatroid.SwapPivots
open SwapComponents SwapLink ProjectedShore CellStars
variable {α : Type} {P Z : α → α → Prop} {M : Rank α}

def weak (Z : α → α → Prop) (x y : α) := x = y ∨ Z x y

theorem inside (c : Cell M P Z) (trans : ∀ x y z, P x y → P y z → P x z)
    (a : α → Nat) (ord : ∀ x y, Z x y → a x < a y)
    (x y : α) (e : Z x y) (missing : ¬P x y) :
    ∃ u v, weak Z x u ∧ arc P Z u v ∧ weak Z v y := by
  by_cases h : ∃ t, Z x t ∧ Z t y
  · obtain ⟨t,l,r⟩ := h
    have := ord x t l
    have := ord t y r
    by_cases b : P x t
    · obtain ⟨u,v,d,f,g⟩ := inside c trans a ord t y r (fun k => missing (trans _ _ _ b k))
      exact ⟨u,v,.inr (d.elim (fun i => i ▸ l) (c.tr _ _ _ l)),f,g⟩
    · obtain ⟨u,v,d,f,g⟩ := inside c trans a ord x t l b
      exact ⟨u,v,d,f,.inr (g.elim (fun i => i.symm ▸ r) (fun k => c.tr _ _ _ k r))⟩
  exact ⟨x,y,.inl rfl,⟨e,missing,fun t l r => h ⟨t,l,r⟩⟩,.inl rfl⟩
termination_by a y - a x
decreasing_by all_goals omega

/-- Each step gives the exact prefix before a sensitive adjacent pair. -/
inductive Pack (M : Rank α) (P Z : α → α → Prop) : Mask α → Nat → Prop
  | done (I) : Pack M P Z I 0
  | step {I S u v k} (sub : Sub I S) (closed : ideal Z S)
      (left : avail Z S u) (right : avail P S v) (second : avail Z (add u S) v)
      (yes : wins M u S) (no : ¬wins M u (add v S))
      (tail : Pack M P Z (add v (add u S)) k) : Pack M P Z I (k+1)

theorem pack (c : Cell M P Z) (trans : ∀ x y z, P x y → P y z → P x z)
    (a : α → Nat) (ord : ∀ x y, Z x y → a x < a y)
    (es : List (α × α)) (I : Mask α) (init : ideal Z I)
    (live : ∀ e ∈ es, Z e.1 e.2 ∧ ¬P e.1 e.2 ∧ ¬I e.1)
    (tri : es.Pairwise (fun e f => ¬weak Z f.1 e.2)) :
    Pack M P Z I es.length := by
  induction es generalizing I with
  | nil => exact .done I
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    have l := live (x,y) (by simp)
    obtain ⟨u,v,d,f,g⟩ := inside c trans a ord x y l.1 l.2.1
    have nu : ¬ I u := fun h => l.2.2 (d.elim (fun eq => eq.symm ▸ h) (fun t => init _ _ t h))
    let S : Mask α := fun z => I z ∨ (Z z v ∧ z ≠ u)
    have close : ideal Z S := by
      intro i j e h
      exact h.elim (fun z => .inl (init _ _ e z)) fun z =>
        .inr ⟨c.tr _ _ _ e z.1,fun eq => f.2.2 j (eq ▸ e) z.1⟩
    have left : avail Z S u := by
      refine ⟨fun h => h.elim nu (fun z => z.2 rfl),fun i p => .inr ⟨c.tr _ _ _ p f.1,?_⟩⟩
      exact fun eq => c.irr u (eq ▸ p)
    have nv : ¬S v := fun h => h.elim (fun z => nu (init _ _ f.1 z)) (fun z => c.irr v z.1)
    have right : avail P S v := ⟨nv,fun i p => .inr ⟨c.inc _ _ p,fun eq => f.2.1 (eq ▸ p)⟩⟩
    have second : avail Z (add u S) v := by
      refine ⟨fun h => h.elim (fun eq => c.irr u (eq ▸ f.1)) nv,?_⟩
      intro i p
      by_cases t : i = u
      · exact .inl t
      exact .inr (.inr ⟨p,t⟩)
    obtain ⟨_,_,_,yes,no⟩ := gap c f close left right second
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp tri
    refine .step (fun _ h => .inl h) close left right second yes no
      (ih _ (plus (plus close left) second) ?_ rest)
    intro e m
    obtain ⟨p,q,r⟩ := live e (by simp [m])
    refine ⟨p,q,fun h => head e m ?_⟩
    change weak Z e.1 y
    have h' : weak Z e.1 v := by
      rcases h with z|z|z|z
      · exact .inl z
      · exact .inr (z.symm ▸ f.1)
      · exact (r z).elim
      · exact .inr z.1
    exact h'.elim (fun eq => eq.symm ▸ g)
      (fun s => .inr (g.elim (fun eq => eq ▸ s) (c.tr _ _ _ s)))

end LinearMatroid.SwapPivots

namespace LinearMatroid.SwapPivots
variable {α : Type}

open Classical
/-- A price is the position of the first pivot above the source.
Here positions denote the gap immediately *before* that label. -/
noncomputable def price (Z : α → α → Prop) (w : α → Nat) (x : α) : List (α × α) → Nat
  | [] => 0
  | p::ps => if Z x p.2 then w p.2 else price Z w x ps

open Classical in
theorem schedule (Z : α → α → Prop) (w : α → Nat)
    (ord : ∀ x y, Z x y → w x < w y)
    (es : List (α × α)) (legal : ∀ e ∈ es, Z e.1 e.2)
    (roles : ∀ e ∈ es, ∀ f ∈ es, e.1 ≠ f.2) :
    ∃ ps : List (α × α), ps ⊆ es ∧
      ps.Pairwise (fun e f => ¬weak Z f.1 e.2) ∧
      ∀ e ∈ es, w e.1 < price Z w e.1 ps ∧ price Z w e.1 ps ≤ w e.2 := by
  by_cases empty : es = []
  · exact ⟨[],by simp [empty]⟩
  obtain ⟨p,hp,least⟩ : ∃ p ∈ es, ∀ e ∈ es, w p.2 ≤ w e.2 := by
    clear legal roles
    induction es with
    | nil => contradiction
    | cons e es ih =>
      by_cases h : es = []
      · exact ⟨e, by simp, by simp [h]⟩
      obtain ⟨q,m,b⟩ := ih h
      by_cases l : w e.2 ≤ w q.2
      · exact ⟨e, by simp, fun f hf => (List.mem_cons.mp hf).elim
          (fun eq => eq ▸ Nat.le_refl _) (fun i => Nat.le_trans l (b f i))⟩
      exact ⟨q, by simp [m], fun f hf => (List.mem_cons.mp hf).elim
        (fun eq => eq ▸ Nat.le_of_not_ge l) (b f)⟩
  let rest := es.filter (fun e => decide (¬Z e.1 p.2))
  have sub : rest ⊆ es := fun _ m => (List.mem_filter.mp m).1
  obtain ⟨ps,s,t,b⟩ := schedule Z w ord rest (fun e m => legal e (sub m))
    (fun e m f h => roles e (sub m) f (sub h))
  refine ⟨p::ps,List.cons_subset.mpr ⟨hp,fun _ m => sub (s m)⟩,
    List.pairwise_cons.mpr ⟨?_,t⟩,?_⟩
  · intro f m
    have r := s m
    simp only [rest,List.mem_filter,decide_eq_true_eq] at r
    exact fun d => d.elim (roles f r.1 p hp) r.2
  intro e m
  rw [price]
  split
  next h => exact ⟨ord _ _ h,least e m⟩
  next h => exact b e (by simp [rest,m,h])
termination_by es.length
decreasing_by simp_wf; exact ⟨p.1,⟨p.2,hp⟩,legal p hp⟩

end LinearMatroid.SwapPivots

namespace LinearMatroid.SwapPivots
open SwapComponents SwapLink ProjectedShore CellStars
variable {α ι : Type} {P Z : α → α → Prop} {M : Rank α}

/-- All private covers can be exposed at a common prefix. Any
subset of their tails can be taken first, each raising rank. -/
theorem frontier (c : Cell M P Z) (u v : ι → α)
    (edge : ∀ i, arc P Z (u i) (v i))
    (cross : ∀ i j, Z (u i) (v j) → i = j) :
    ∃ S, ideal Z S ∧ ∀ i, avail Z S (u i) ∧ avail P S (v i) ∧
      drops M S (u i) (v i) ∧
      ∀ T : Mask α, Sub S T → (∀ t, T t → S t ∨ ∃ j, t = u j) →
        ¬T (u i) → wins M (u i) T := by
  let S : Mask α := fun t => ∀ i, ¬weak Z (u i) t
  have h : ideal Z S := by
    intro x y l b i d
    exact b i (.inr (d.elim (fun eq => eq.symm ▸ l) (fun e => c.tr _ _ _ e l)))
  have a (i) : avail Z S (u i) := by
    refine ⟨fun b => b i (.inl rfl),?_⟩
    intro t p j d
    have l : Z (u j) (u i) := d.elim (fun eq => eq.symm ▸ p) (fun e => c.tr _ _ _ e p)
    have e := cross j i (c.tr _ _ _ l (edge i).1)
    exact c.irr (u i) (e ▸ l)
  refine ⟨S,h,?_⟩
  intro i
  have miss : ¬S (v i) := fun b => b i (.inr (edge i).1)
  have ne : v i ≠ u i := fun e => c.irr (u i) (e ▸ (edge i).1)
  have prev (t) (l : Z t (v i)) (d : t ≠ u i) : S t := by
    intro j e
    have q := cross j i (e.elim (fun eq => eq.symm ▸ l) (fun b => c.tr _ _ _ b l))
    subst j
    exact e.elim (fun eq => d eq.symm) (fun b => (edge i).2.2 t b l)
  have b : avail P S (v i) := ⟨miss,fun t l =>
    prev t (c.inc _ _ l) (fun eq => (edge i).2.1 (eq ▸ l))⟩
  have d : avail Z (add (u i) S) (v i) := by
    refine ⟨fun r => r.elim ne miss,?_⟩
    intro t l
    by_cases e : t = u i
    · exact .inl e
    exact .inr (prev t l e)
  obtain ⟨one,_,drop,_⟩ := gap c (edge i) h (a i) b d
  refine ⟨a i,b,drop,?_⟩
  intro T sub only live
  have t : ideal Z T := by
    intro x y p m
    rcases only y m with l|⟨j,rfl⟩
    · exact sub _ (h _ _ p l)
    exact sub _ ((a j).2 _ p)
  have eq (U) (z : ideal Z U) := (c.exactZero U
    (fun x y l => z x y (c.inc x y l))).mp z
  have l := eq T t
  have r := eq _ (plus t (show avail Z T (u i) from
    ⟨live,fun x p => sub _ ((a i).2 x p)⟩))
  have := c.step T (u i) live
  unfold wins
  omega

end LinearMatroid.SwapPivots
