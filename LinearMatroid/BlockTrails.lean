import LinearMatroid.FlagPaths

/-! Antichains of inverted exchanges are exactly sets cut by a moving
threshold, up to taking subsets. Blocks may have arbitrary rank. -/
namespace LinearMatroid.BlockTrails
open InversionMatch FlagPaths
variable {α : Type} {M : Rank α} {p q : Order α}

structure Layout (p q : Order α) where
  row : α → Nat
  sorted : ∀ {x y}, p.pos x < p.pos y → row x ≤ row y
  stable : ∀ {x y}, p.pos x < p.pos y → row x = row y → q.pos x < q.pos y

variable (f : Layout p q) (a d : Edge M p q)

theorem forward : f.row a.b < f.row a.x := by
  obtain ⟨h,l⟩ := inversion a.ok
  exact Nat.lt_of_le_of_ne (f.sorted h) (fun e => Nat.not_lt_of_ge (Nat.le_of_lt l) (f.stable h e))

def before : Prop := f.row a.x ≤ f.row d.b ∧ q.pos d.b ≤ q.pos a.x

theorem projections (h : before f a d) :
    f.row a.b < f.row d.b ∧ f.row a.x < f.row d.x ∧
    q.pos d.b < q.pos a.b ∧ q.pos d.x < q.pos a.x := by
  obtain ⟨u,v⟩ := h
  have := forward f a
  have := forward f d
  have := (inversion a.ok).2
  have := (inversion d.ok).2
  omega

theorem trans {z : Edge M p q} (h : before f a d) (k : before f d z) :
    before f a z := by
  obtain ⟨l,_,t,_⟩ := projections f d z k
  exact ⟨Nat.le_trans h.1 (Nat.le_of_lt l), Nat.le_trans (Nat.le_of_lt t) h.2⟩

def low (t : Nat → Nat) (x : α) := q.pos x < t (f.row x)

def crosses (t : Nat → Nat) := ¬low f t a.b ∧ low f t a.x

def rising (t : Nat → Nat) := ∀ {i j}, i ≤ j → t i ≤ t j

theorem balance {t : Nat → Nat} (h : rising t) :
    (if decide (q.pos a.x < t (f.row a.x)) then 1 else 0 : Nat) =
    (if decide (q.pos a.b < t (f.row a.b)) then 1 else 0 : Nat) +
    (if decide (t (f.row a.b) ≤ q.pos a.b ∧ q.pos a.x < t (f.row a.x)) then 1 else 0 : Nat) := by
  have := h (Nat.le_of_lt (forward f a))
  have := (inversion a.ok).2
  simp only [decide_eq_true_eq]
  split <;> split <;> split <;> omega

/-- The threshold at a row is the maximum target position seen
so far plus one, with zero for an empty prefix. -/
theorem cut (S : Edge M p q → Prop) :
    (∀ u v, S u → S v → ¬before f u v) ↔
      ∃ t, rising t ∧ ∀ u, S u → crosses f u t := by
  constructor
  · intro anti
    let good := fun i k => ∀ u, S u → f.row u.x ≤ i → q.pos u.x < k
    have least : ∀ i, ∃ k, good i k ∧ ∀ j, good i j → k ≤ j := by
      intro i
      suffices ∀ n, good i n → ∃ k, good i k ∧ ∀ j, good i j → k ≤ j from
        this q.size (fun u _ _ => q.bound u.x)
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro ok
        by_cases w : ∃ j < n, good i j
        · obtain ⟨j,l,v⟩ := w
          exact ih j l v
        exact ⟨n,ok,fun j g => Nat.le_of_not_gt (fun l => w ⟨j,l,g⟩)⟩
    let t := fun i => Classical.choose (least i)
    have spec : ∀ i, good i (t i) ∧ ∀ j, good i j → t i ≤ j :=
      fun i => Classical.choose_spec (least i)
    refine ⟨t, ?_, ?_⟩
    · intro i j le
      exact (spec i).2 _ (fun u s e => (spec j).1 u s (Nat.le_trans e le))
    · intro u s
      refine ⟨Nat.not_lt_of_ge ?_, (spec _).1 u s (Nat.le_refl _)⟩
      apply (spec (f.row u.b)).2
      intro v sv l
      exact Nat.lt_of_not_ge (fun g => anti v u sv s ⟨l,g⟩)
  · rintro ⟨t,h,c⟩ u v su sv ⟨l,g⟩
    have := h l
    have a := (c u su).2
    have b := (c v sv).1
    unfold low at a b
    omega

def widthAtMost (M : Rank α) (K : Nat) :=
  ∀ t, rising t → ∀ l : List (Edge M p q), l.Nodup →
    (∀ e ∈ l, crosses f e t) → l.length ≤ K

private theorem greatest (P : Nat → Prop) (z : P 0) (K : Nat) :
    ∃ i, P i ∧ i ≤ K ∧ ∀ j, P j → j ≤ K → j ≤ i := by
  induction K with
  | zero => exact ⟨0,z,Nat.le_refl _,fun _ _ h => h⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨_,h,Nat.le_refl _,fun _ _ l => l⟩
    obtain ⟨i,u,v,w⟩ := ih
    exact ⟨i,u,by omega,fun j g l => w j g (by
      have : j ≠ n+1 := fun e => h (e ▸ g)
      omega)⟩

/-- Patience sorting on either projection. Within a colour, later
blocks have cheaper keys and no two keys share a block. -/
theorem cover {K : Nat} (bound : widthAtMost f M K)
    (key : Edge M p q → α) (side : key = Edge.b ∨ key = Edge.x) :
    ∃ c : Edge M p q → Nat, (∀ e, c e < K) ∧
      ∀ u v, c u = c v → f.row (key u) ≤ f.row (key v) →
        q.pos (key v) ≤ q.pos (key u) := by
  let R := fun u v => f.row (key v) ≤ f.row (key u) ∧ q.pos (key v) < q.pos (key u)
  have inc : ∀ u v, before f u v →
      f.row (key u) < f.row (key v) ∧ q.pos (key v) < q.pos (key u) := by
    intro u v h
    have g := projections f u v h
    rcases side with e|e <;> rw [e]
    · exact ⟨g.1,g.2.2.1⟩
    · exact ⟨g.2.1,g.2.2.2⟩
  have short : ∀ l : List (Edge M p q), l.Pairwise R → l.length ≤ K := by
    intro l h
    have anti : ∀ u v, u ∈ l → v ∈ l → ¬before f u v := by
      induction l with
      | nil => simp
      | cons e l ih =>
        rw [List.pairwise_cons] at h
        intro u v a b g
        obtain ⟨s,t⟩ := inc u v g
        rcases List.mem_cons.mp a with rfl|ha <;> rcases List.mem_cons.mp b with rfl|hb
        · omega
        · have := (h.1 v hb).1; omega
        · have := (h.1 u ha).2; omega
        · exact ih h.2 u v ha hb g
    obtain ⟨t,m,w⟩ := (cut f (fun e => e ∈ l)).mp anti
    exact bound t m l (h.imp (fun {u v} h e => by subst v; exact Nat.lt_irrefl _ h.2)) w
  let P := fun e n => ∃ l : List (Edge M p q), l.length = n ∧ (e::l).Pairwise R
  have ex := fun e => greatest (P e) ⟨[],rfl,by simp⟩ K
  let c := fun e => Classical.choose (ex e)
  have spec := fun e => Classical.choose_spec (ex e)
  refine ⟨c, ?_, ?_⟩
  · intro e
    obtain ⟨l,h,g⟩ := (spec e).1
    change l.length = c e at h
    have := short _ g
    simp only [List.length_cons] at this
    omega
  intro u v eq le
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨l,h,g⟩ := (spec u).1
  change l.length = c u at h
  have a : (v::u::l).Pairwise R := by
    refine List.pairwise_cons.mpr ⟨?_,g⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨le,lt⟩
    · have b := (List.pairwise_cons.mp g).1 z hz
      exact ⟨Nat.le_trans b.1 le,Nat.lt_trans b.2 lt⟩
  have b := short _ a
  simp only [List.length_cons] at b
  have d : (u::l).length ≤ c v := (spec v).2.2 _ ⟨_,rfl,a⟩ (by simp; omega)
  simp only [List.length_cons] at d
  omega

end LinearMatroid.BlockTrails
