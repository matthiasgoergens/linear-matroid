import LinearMatroid.CutCount

/-! A lower bound for simultaneous causal forecasts with deadlines.
A row has a word of h digits. At step i we offer digit thresholds only
when the public state already fixes the prefix before i. -/
namespace LinearMatroid.ForecastDeadlines
open Classical CutCount
noncomputable section
variable {Z R W : Type}

/-- The states are indexed by the number of completed rounds. -/
structure Game (Z R W : Type) where
  h : Nat
  rows : List R
  words : List W
  val : Z → R → W
  digit : W → Nat → Nat
  tr : Z → List Bool
  same : Nat → Z → Z → Prop
  refine : ∀ i j x y, i ≤ j → same j x y → same i x y
  final : ∀ x y, tr x = tr y → same h x y
  valid : ∀ x r, val x r ∈ words
  read : ∀ a b, (∀ i, i < h → digit a i = digit b i) → a = b
  ext : ∀ x y, (∀ r ∈ rows, val x r = val y r) → x = y

variable (G : Game Z R W)

def fixed (x : Z) (r : R) (i : Nat) :=
  ∀ y, G.same i x y → ∀ j, j < i → G.digit (G.val x r) j = G.digit (G.val y r) j

/-- A plan can request lower or upper support at a single digit.
The number in the message is the actual digit on the witnessing input. -/
abbrev Request := Nat × Nat × Bool

def supports (x : Z) (r : R) (q : Request) :=
  if q.2.2 then q.2.1 ≤ G.digit (G.val x r) q.1 else G.digit (G.val x r) q.1 ≤ q.2.1

def miss (x : Z) (r : R) (q : Request) :=
  q.1 < G.h ∧ fixed G x r q.1 ∧ supports G x r q ∧
    ∃ y, G.same (q.1+1) x y ∧ ¬supports G y r q

theorem advance (x : Z) (r : R) (ok : ¬∃ q, miss G x r q) :
    ∀ i, i ≤ G.h → fixed G x r i := by
  intro i
  induction i with
  | zero => intro _ y _ j hj; omega
  | succ i ih =>
    intro hi y hy j hj
    have pre := ih (by omega)
    by_cases h : j < i
    · exact pre y (G.refine _ _ _ _ (by omega) hy) j h
    have ji : j = i := by omega
    subst j
    let a := G.digit (G.val x r) i
    let b := G.digit (G.val y r) i
    change a = b
    rcases Nat.lt_trichotomy a b with l|e|g
    · exact False.elim (ok ⟨(i,a,false),hi,pre,by simp [supports,a],y,hy,
        by simpa [supports] using Nat.not_le.mpr l⟩)
    · exact e
    · exact False.elim (ok ⟨(i,a,true),hi,pre,by simp [supports,a],y,hy,
        by simpa [supports] using Nat.not_le.mpr g⟩)

def bad (t : List Bool) : List R :=
  G.rows.filter fun r => decide (∃ x y, G.tr x = t ∧ G.tr y = t ∧ G.val x r ≠ G.val y r)

def Budget (k : Nat) :=
  ∀ x (p : R → Option Request), (∀ r q, p r = some q → miss G x r q) →
    (G.rows.filter fun r => (p r).isSome).length ≤ k

theorem ambiguous (k : Nat) (budget : Budget G k) (x : Z) :
    (bad G (G.tr x)).length ≤ k := by
  let p : R → Option Request := fun r =>
    if h : ∃ q, miss G x r q then some h.choose else none
  have hp : ∀ r q, p r = some q → miss G x r q := by
    intro r q
    unfold p
    split
    · next h => intro e; cases e; exact h.choose_spec
    · simp
  have imp (r : R) (h : ∃ u v, G.tr u = G.tr x ∧ G.tr v = G.tr x ∧ G.val u r ≠ G.val v r) :
      ∃ q, miss G x r q := by
    apply Classical.byContradiction
    intro no
    have a := advance G x r no G.h (Nat.le_refl _)
    obtain ⟨u,v,hu,hv,ne⟩ := h
    exact ne ((G.read _ _ (a u (G.final x u hu.symm))).symm.trans
      (G.read _ _ (a v (G.final x v hv.symm))))
  apply Nat.le_trans _ (budget x p hp)
  unfold bad
  generalize G.rows = rs
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.filter_cons]
    split
    · next h =>
      have a := imp r (of_decide_eq_true h)
      have b : (p r).isSome = true := by simp only [p,dite_eq_left a]; rfl
      rw [ite_eq_left b]
      simpa only [List.length_cons,Nat.succ_le_succ_iff] using ih
    · split
      · simp only [List.length_cons]; omega
      · exact ih

def patch (rs : List R) (x : Z) := rs.map (G.val x)

theorem unique (x y : Z) (t : G.tr x = G.tr y)
    (a : patch G (bad G (G.tr x)) x = patch G (bad G (G.tr y)) y) : x = y := by
  rw [← t] at a
  apply G.ext
  intro r hr
  apply Classical.byContradiction
  intro ne
  have m : r ∈ bad G (G.tr x) :=
    List.mem_filter.mpr ⟨hr,decide_eq_true ⟨x,y,rfl,t.symm,ne⟩⟩
  exact ne (List.map_inj_left.mp a r m)

/-- Pad the patches by repeating a public word. -/
def code (k : Nat) (d : W) (x : Z) :=
  let a := patch G (bad G (G.tr x)) x
  a ++ List.replicate (k - a.length) d

theorem fast [Inhabited Z] (zs : List Z) (nd : zs.Nodup) (d : W) (hd : d ∈ G.words)
    (k t : Nat) (budget : Budget G k) :
    (zs.filter fun z => (G.tr z).length ≤ t).length ≤ 2^(t+1) * G.words.length^k := by
  let dec := fun (u : List Bool) (a : List W) =>
    if h : ∃ z, G.tr z = u ∧ code G k d z = a then h.choose else default
  rw [← seqs_length]
  apply DecodeBound.few_fast zs nd G.tr id _ dec
  intro x _
  refine ⟨code G k d x,?_,?_⟩
  · have len : (code G k d x).length = k := by
      have := ambiguous G k budget x
      simp [code,patch]; omega
    have mem : ∀ w ∈ code G k d x, w ∈ G.words := by
      intro w hw
      simp only [code,patch,List.mem_append,List.mem_map] at hw
      rcases hw with ⟨r,_,rfl⟩|h
      · exact G.valid x r
      · simp at h
        grind
    simpa only [len] using seqs_mem G.words _ mem
  · simp only [id,dec]
    split
    · next h =>
      suffices ∀ y, G.tr y = G.tr x ∧ code G k d y = code G k d x → y = x from
        this _ h.choose_spec
      rintro y ⟨t',a⟩
      apply unique G _ _ t'
      simp only [code,patch,List.length_map,t'] at a
      rw [t']
      exact List.append_cancel_right a
    · next h => exact False.elim (h ⟨x,rfl,rfl⟩)

end
end LinearMatroid.ForecastDeadlines

namespace LinearMatroid.ForecastDeadlines

/-- When a public prefix grows or a deadline is missed, cumulative
misses pay for all digits still unknown at the last round. -/
theorem remaining (h : Nat) (known misses : Nat → Nat)
    (step : ∀ i, i < h → known i < h →
      known i + 1 ≤ known (i+1) + misses i)
    (mono : ∀ i, i < h → known i ≤ known (i+1)) :
    h ≤ known h + ((List.range h).map misses).sum := by
  suffices ∀ i, i ≤ h → i ≤ known i + ((List.range i).map misses).sum from
    this h (Nat.le_refl _)
  intro i
  induction i with
  | zero => omega
  | succ i ih =>
    intro hi
    specialize ih (by omega)
    rw [List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_singleton,List.sum_singleton]
    have := mono i hi
    by_cases e : known i < h
    · specialize step i hi e
      omega
    · omega

/-- Active forecasts pay for unresolved ones. Blanks keep full mass.
Units on the right are halves of the old units. -/
theorem activeMass (blanks active left b : Nat) (probe : 2^b * left ≤ active) :
    2*blanks + active + 2^b * left ≤ 2*(blanks + active) := by omega

/-- Log credit of a record with R nonblank appearances, D missed
deadlines and initial mass at least 2^(-C). -/
theorem sparseBudget (R D b C : Nat) (mass : 2^(b*D) ≤ 2^R * 2^C) :
    b*D ≤ R + C := by
  rw [← Nat.pow_add] at mass
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp mass

end LinearMatroid.ForecastDeadlines

namespace LinearMatroid.ForecastDeadlines
open Classical
variable {Z R W : Type}

/-- In the common-round game a row whose public prefix stalls has
a true signed request at that digit which the round failed to settle. -/
theorem stalled (G : Game Z R W) (x : Z) (r : R) (i j : Nat)
    (pre : ∀ y, G.same i x y → ∀ l, l < j →
      G.digit (G.val x r) l = G.digit (G.val y r) l)
    (stuck : ¬∀ y, G.same (i+1) x y → ∀ l, l < j+1 →
      G.digit (G.val x r) l = G.digit (G.val y r) l) :
    ∃ side, let q := (j,G.digit (G.val x r) j,side)
            supports G x r q ∧ ∃ y, G.same (i+1) x y ∧ ¬supports G y r q := by
  apply Classical.byContradiction
  intro no
  apply stuck
  intro y hy l hl
  by_cases a : l < j
  · exact pre y (G.refine _ _ _ _ (by omega) hy) l a
  have : l = j := by omega
  subst l
  rcases Nat.lt_trichotomy (G.digit (G.val x r) j) (G.digit (G.val y r) j) with h|e|h
  · exact False.elim (no ⟨false,by simp [supports],y,hy,by simp [supports,h]⟩)
  · exact e
  · exact False.elim (no ⟨true,by simp [supports],y,hy,by simp [supports,h]⟩)

end LinearMatroid.ForecastDeadlines
