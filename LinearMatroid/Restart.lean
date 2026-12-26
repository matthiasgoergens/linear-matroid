import LinearMatroid.DotCells

/-! Slice a second order at discrepancies. Sort within each slice by the
first order, then recompute dots. A protected source can change partners. -/
namespace LinearMatroid.Restart
open InversionMatch DotCells
variable {α : Type} {A B : Rank α} {p q t : Order α} {x y z : α}

/-- t orders the slices by Q, using P within the slice [l,h). -/
structure Window (p q t : Order α) (l h : Nat) : Prop where
  before : ∀ u v, t.pos u < t.pos v → p.pos u < p.pos v ∨ q.pos u < q.pos v
  inside : ∀ u v, t.pos u < t.pos v → l ≤ q.pos u → q.pos v < h → p.pos u < p.pos v
  right : ∀ u v, t.pos u < t.pos v → q.pos v < h → q.pos u < h

/-- All marginal tests agree on the interval after its prefix. -/
def Clean (A B : Rank α) (q : Order α) (l h : Nat) :=
  ∀ (D : Mask α) (v : α), (∀ a, q.pos a < l → D a) →
    (∀ a, D a → q.pos a < h) → q.pos v < h →
    (A.r D < A.r (add v D) ↔ B.r D < B.r (add v D))

variable {l h : Nat}

theorem protect (w : Window p q t l h) (d : dot A p q x y)
    (lo : l ≤ q.pos y) (hi : q.pos x < h) :
    ∃ z, dot A t q x z ∧ q.pos y ≤ q.pos z := by
  have start : live A t q x (q.pos y) := by
    apply Rank.smaller _ d.1
    intro u hu
    rcases hu with e | e
    · by_cases g : q.pos u < l
      · exact Or.inr (by omega)
      exact Or.inl (w.inside u x e (by omega) hi)
    exact Or.inr (by omega)
  have winner : win A t x := Rank.smaller (fun _ e => Or.inl e) start
  obtain ⟨z,dz⟩ := existsDot winner q
  exact ⟨z,dz,Nat.le_of_not_gt fun a => dz.2 (earlier (by omega) start)⟩

theorem transfer (w : Window p q t l h) (clean : Clean A B q l h)
    (d : dot A t q x z) (lo : l ≤ q.pos z) (hi : q.pos x < h)
    (ne : x ≠ z) : dot B t q x z := by
  have e := direction d ne
  have eq (j : Nat) (jl : l ≤ j) (jh : j ≤ h) :
      live A t q x j ↔ live B t q x j := by
    apply clean _ _ (fun _ ha => Or.inr (by omega)) _ hi
    intro a ha
    rcases ha with ha | ha
    · exact w.right a x ha hi
    omega
  exact ⟨(eq _ lo (by omega)).mp d.1, fun a => d.2 ((eq _ (by omega) (by omega)).mpr a)⟩

theorem row (xs : List α) (full : ∀ a, a ∈ xs)
    (S : Supports A p) (c : Mask α) (respect : Respects S q c)
    (before : ∀ u v, t.pos u < t.pos v → p.pos u < p.pos v ∨ q.pos u < q.pos v)
    (d : dot A t q x z) (wx : win A p x) (cx : c x) : c z := by
  let D := rect t q x (q.pos z)
  have side (u : α) (hu : D u ∨ u = z) (b : α) (hb : S.s u b) :
      D b ∨ (c b ↔ c u) := by
    by_cases a : D b
    · exact Or.inl a
    right
    by_cases e : b = u
    · subst b; rfl
    apply respect u b hb
    have pb := S.early u b hb
    have neq : q.pos b ≠ q.pos u := fun h => e (q.inj h)
    simp only [D,rect] at a hu
    rcases hu with (f|f)|rfl
    · apply Classical.byContradiction
      intro h
      have qb : q.pos b < q.pos u := by omega
      have tb : t.pos u < t.pos b := by omega
      rcases before u b tb with f|f <;> omega
    · omega
    · omega
  have no := d.2
  unfold live at no
  rw [nextRect] at no
  exact parallelCell xs full S c D side wx d.1 no cx


/-- A new partner in the other basis, with both cut certificates.
The same t is used for every source, giving global injectivity. -/
theorem rematch (xs : List α) (full : ∀ a, a ∈ xs)
    (S : Supports A p) (T : Supports B q)
    (w : Window p q t l h) (clean : Clean A B q l h)
    (d : dot A p q x y) (lo : l ≤ q.pos y) (hi : q.pos x < h)
    (lose : ¬ win A q x) :
    ∃ z, dot A t q x z ∧ win A q z ∧ win B q z ∧
      p.pos x < p.pos z ∧ q.pos z < q.pos x ∧ q.pos y ≤ q.pos z ∧
      (∀ c, Respects S q c → c x → c z) ∧
      (∀ c, Respects T p c → c z → c x) ∧
      (∀ a, dot A t q a z → a = x) := by
  obtain ⟨z,dz,hz⟩ := protect w d lo hi
  have wz := source (transpose dz)
  have ne : x ≠ z := fun e => lose (e.symm ▸ wz)
  have db := transfer w clean dz (by omega) hi ne
  have qz := direction dz ne
  have pz : p.pos x < p.pos z := by
    rcases w.before x z (direction (transpose dz) ne.symm) with e|e <;> omega
  refine ⟨z,dz,wz,source (transpose db),pz,qz,hz,
    fun c hc => row xs full S c hc w.before dz (source d),?_,
    fun a da => unique (transpose da) (transpose dz)⟩
  intro c hc cz
  apply dotCell xs full T c _ (transpose db) cz
  intro u b hb tb
  apply hc u b hb
  have := T.early u b hb
  rcases w.before u b tb with e|e <;> omega

def pref (q : Order α) (j : Nat) : Mask α := fun a => q.pos a < j

/-- Equality of slice totals suffices by rank-increment dominance. -/
theorem cleanOfTotals (R : Rank α)
    (dom : ∀ U V : Mask α, Sub U V →
      A.r V + R.r U ≤ R.r V + A.r U ∧ B.r V + R.r U ≤ R.r V + B.r U)
    (a : A.r (pref q h) + R.r (pref q l) = R.r (pref q h) + A.r (pref q l))
    (b : B.r (pref q h) + R.r (pref q l) = R.r (pref q h) + B.r (pref q l)) :
    Clean A B q l h := by
  intro D v low high hv
  have d := dom (pref q l) D low
  have e := dom D (add v D) (fun _ => Or.inr)
  have f := dom (add v D) (pref q h) (by
    intro u hu
    rcases hu with rfl | h
    · exact hv
    exact high u h)
  omega

end LinearMatroid.Restart

namespace LinearMatroid.Restart
open InversionMatch
variable {α : Type}

/-- Count covered sources only once, even when their intervals hit
several marks. List entries are oriented from X to Y. -/
def covers (q : Order α) (m : Nat) (e : α × α) : Bool :=
  decide (q.pos e.2 < m ∧ m ≤ q.pos e.1)

theorem unionBound (q : Order α) (es : List (α × α)) (ms : List Nat) :
    (es.filter (fun e => ms.any (fun m => covers q m e))).length ≤
    (ms.map (fun m => (es.filter (covers q m)).length)).sum := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    have add (l : List (α × α)) :
        (l.filter (fun e => (m::ms).any (fun i => covers q i e))).length ≤
        (l.filter (covers q m)).length +
        (l.filter (fun e => ms.any (fun i => covers q i e))).length := by
      induction l with
      | nil => simp
      | cons e l step =>
        simp only [List.any_cons] at step
        cases a : covers q m e <;> cases b : ms.any (fun i => covers q i e) <;>
          simp only [List.filter_cons,List.any_cons,a,b,Bool.false_or,Bool.true_or,
            Bool.false_eq_true,ite_false,ite_true,List.length_cons] <;> omega
    simp only [List.map_cons,List.sum_cons]
    exact Nat.le_trans (add es) (Nat.add_le_add_left ih _)

theorem height (q : Order α) (m : Nat) (es : List (α × α))
    (inv : ∀ e ∈ es, q.pos e.2 < q.pos e.1) :
    (es.filter (covers q m)).length + (es.filter (fun e => q.pos e.1 < m)).length =
    (es.filter (fun e => q.pos e.2 < m)).length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have := inv e (by simp)
    have := ih (fun a ha => inv a (by simp [ha]))
    simp only [List.filter_cons,covers,decide_eq_true_eq] at *
    repeat' split
    all_goals try simp only [List.length_cons]
    all_goals omega

end LinearMatroid.Restart
