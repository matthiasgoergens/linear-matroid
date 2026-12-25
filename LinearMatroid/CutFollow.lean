import LinearMatroid.CutTask
import LinearMatroid.CutDecoder

/-!
The decoder of CUT_BARRIER.md, working on the reports alone.

Locations are numbered and location `a` occupies the weight slots
`[a * W, a * W + W)`.  Every location has public residents `res a`, one
of them in its first slot (`low a`) and one in its last (`high a`).  A
satellite has a public home but sits in some other location.

`follow` reads the reports along the component that contains the
residents of the home `a` of a satellite `s`.  It stops at the first cut
that splits the residents of `a` or separates `s` from them, and it
returns three locations:

* the resident location nearest to `a` on the side of `s`, at that cut;
* the last location seen split by a cut whose late side was kept;
* the last location seen split by a cut whose early side was kept.

No rank tree is needed: a cut splits the residents of at most one
location, and the reports show which.

`pair_top`: for two neighbouring locations `x < y` and satellites
`s : x → y`, `s' : y → x`, one of the two is among its three candidates
(the first up to the scale `D` of the pair).

What is assumed here is the structure `World`: the component of the
residents of intact locations contains all of them and their
satellites, and the same holds again in the child minors.  For the
nested matroid this is the intact-location argument of the note.
-/
namespace LinearMatroid.CutFollow

open Runnable CutTask

/-- No two reports are about the same set of labels. -/
def Det (reps : List (List Nat × List Nat)) : Prop :=
  ∀ p ∈ reps, ∀ q ∈ reps, (p.1 ++ p.2).Perm (q.1 ++ q.2) → p = q

/-- What the decoder knows besides the reports. -/
structure Pub where
  r : List Nat → Nat
  res : Nat → List Nat
  home : Nat → Nat
  isRes : Nat → Bool
  low : Nat → Nat
  high : Nat → Nat

/-! ### Small list tools -/

def maxL (L : List Nat) : Nat := L.foldl max 0

def minL : List Nat → Nat
  | [] => 0
  | a :: L => L.foldl min a

theorem foldl_max (L : List Nat) (v c : Nat) :
    v ≤ L.foldl max v ∧ (∀ x ∈ L, x ≤ L.foldl max v) ∧
      (v ≤ c → (∀ x ∈ L, x ≤ c) → L.foldl max v ≤ c) := by
  induction L generalizing v with
  | nil => simp
  | cons a L ih =>
    obtain ⟨h1, h2, h3⟩ := ih (max v a)
    simp only [List.foldl_cons, List.forall_mem_cons]
    exact ⟨by omega, ⟨by omega, h2⟩, fun hv hc => h3 (by have := hc.1; omega) hc.2⟩

theorem foldl_min (L : List Nat) (v c : Nat) :
    L.foldl min v ≤ v ∧ (∀ x ∈ L, L.foldl min v ≤ x) ∧
      (c ≤ v → (∀ x ∈ L, c ≤ x) → c ≤ L.foldl min v) := by
  induction L generalizing v with
  | nil => simp
  | cons a L ih =>
    obtain ⟨h1, h2, h3⟩ := ih (min v a)
    simp only [List.foldl_cons, List.forall_mem_cons]
    exact ⟨by omega, ⟨by omega, h2⟩, fun hv hc => h3 (by have := hc.1; omega) hc.2⟩

theorem le_maxL (L : List Nat) (x : Nat) (h : x ∈ L) : x ≤ maxL L :=
  (foldl_max L 0 0).2.1 x h

theorem maxL_le (L : List Nat) (c : Nat) (h : ∀ x ∈ L, x ≤ c) : maxL L ≤ c :=
  (foldl_max L 0 c).2.2 (Nat.zero_le _) h

theorem minL_le (L : List Nat) (x : Nat) (h : x ∈ L) : minL L ≤ x := by
  cases L with
  | nil => simp at h
  | cons a L =>
    obtain ⟨h1, h2, _⟩ := foldl_min L a 0
    rcases List.mem_cons.mp h with e | e
    · subst e
      exact h1
    · exact h2 x e

theorem le_minL (L : List Nat) (c : Nat) (ne : L ≠ []) (h : ∀ x ∈ L, c ≤ x) : c ≤ minL L := by
  cases L with
  | nil => exact absurd rfl ne
  | cons a L =>
    exact (foldl_min L a c).2.2 (h a (by simp)) (fun x hx => h x (by simp [hx]))

theorem argmin (pos : Nat → Nat) (L : List Nat) (ne : L ≠ []) :
    ∃ v ∈ L, ∀ x ∈ L, pos v ≤ pos x := by
  induction L with
  | nil => exact absurd rfl ne
  | cons a L ih =>
    by_cases e : L = []
    · subst e
      exact ⟨a, by simp, by simp⟩
    · obtain ⟨v, vl, vm⟩ := ih e
      by_cases c : pos a ≤ pos v
      · refine ⟨a, by simp, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_refl _
        · exact Nat.le_trans c (vm x hx)
      · refine ⟨v, by simp [vl], fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact vm x hx

theorem find_agree {α : Type} (L : List α) (p q : α → Bool) (c : α)
    (h : L.find? p = some c) (imp : ∀ c' ∈ L, q c' = true → p c' = true) (qc : q c = true) :
    L.find? q = some c := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    by_cases pa : p a = true
    · simp only [List.find?_cons, pa] at h
      injection h with h
      subst h
      simp only [List.find?_cons, qc]
    · have qa : q a = false := by
        cases e : q a with
        | false => rfl
        | true => exact absurd (imp a (by simp) e) pa
      have pa' : p a = false := by simpa using pa
      simp only [List.find?_cons, pa'] at h
      simp only [List.find?_cons, qa]
      exact ih h (fun c' hc' => imp c' (by simp [hc']))

theorem find_exists {α : Type} (L : List α) (p : α → Bool) (a : α) (m : a ∈ L) (pa : p a = true) :
    ∃ c, L.find? p = some c := by
  cases h : L.find? p with
  | some c => exact ⟨c, rfl⟩
  | none => exact absurd pa (by simpa using List.find?_eq_none.mp h a m)

theorem loc_unique (c z W p : Nat) (a1 : c * W < p) (a2 : p < c * W + W)
    (b1 : z * W < p) (b2 : p < z * W + W) : c = z := by
  have h1 : c * W < (z + 1) * W := by rw [Nat.succ_mul]; omega
  have h2 : z * W < (c + 1) * W := by rw [Nat.succ_mul]; omega
  have := Nat.lt_of_mul_lt_mul_right h1
  have := Nat.lt_of_mul_lt_mul_right h2
  omega

/-! ### The decoder -/

/-- The component of `(M / C) | live` that contains `x`. -/
def child (r : List Nat → Nat) (C live : List Nat) (x : Nat) : List Nat :=
  ((components r C live).find? (fun c => decide (x ∈ c))).getD []

/-- The locations of the residents in `l`. -/
def locs (P : Pub) (l : List Nat) : List Nat := (l.filter P.isRes).map P.home

/-- A location with residents on both sides of the cut. -/
def splitLoc (P : Pub) (e l : List Nat) : Option Nat :=
  (locs P e).find? (fun c => decide (c ∈ locs P l))

def follow (P : Pub) (reps : List (List Nat × List Nat)) (a s : Nat) :
    Nat → List Nat → List Nat → Nat → Nat → Nat × Nat × Nat
  | 0, _, _, lo, hi => (0, lo, hi)
  | fuel + 1, C, comp, lo, hi =>
    match reps.find? (fun q => (q.1 ++ q.2).isPerm comp) with
    | none => (0, lo, hi)
    | some (e, l) =>
      if ∀ u ∈ P.res a, u ∈ e then
        if s ∈ e then
          follow P reps a s fuel C (child P.r C e (P.low a)) lo ((splitLoc P e l).getD hi)
        else (minL (locs P l), lo, hi)
      else if ∀ u ∈ P.res a, u ∈ l then
        if s ∈ l then
          follow P reps a s fuel (e ++ C) (child P.r (e ++ C) l (P.low a))
            ((splitLoc P e l).getD lo) hi
        else (maxL (locs P e), lo, hi)
      else (0, lo, hi)

variable {P : Pub} {reps : List (List Nat × List Nat)} {a s fuel : Nat}
  {C comp e l : List Nat} {lo hi : Nat}

theorem follow_L (h : reps.find? (fun q => (q.1 ++ q.2).isPerm comp) = some (e, l))
    (ha : ∀ u ∈ P.res a, u ∈ e) (hs : s ∈ e) :
    follow P reps a s (fuel + 1) C comp lo hi =
      follow P reps a s fuel C (child P.r C e (P.low a)) lo ((splitLoc P e l).getD hi) := by
  simp only [follow, h, eq_true ha, eq_true hs, ↓reduceIte]

theorem follow_Lstop (h : reps.find? (fun q => (q.1 ++ q.2).isPerm comp) = some (e, l))
    (ha : ∀ u ∈ P.res a, u ∈ e) (hs : s ∉ e) :
    follow P reps a s (fuel + 1) C comp lo hi = (minL (locs P l), lo, hi) := by
  simp only [follow, h, eq_true ha, eq_false hs, ↓reduceIte]

theorem follow_R (h : reps.find? (fun q => (q.1 ++ q.2).isPerm comp) = some (e, l))
    (na : ¬ ∀ u ∈ P.res a, u ∈ e) (ha : ∀ u ∈ P.res a, u ∈ l) (hs : s ∈ l) :
    follow P reps a s (fuel + 1) C comp lo hi =
      follow P reps a s fuel (e ++ C) (child P.r (e ++ C) l (P.low a))
        ((splitLoc P e l).getD lo) hi := by
  simp only [follow, h, eq_false na, eq_true ha, eq_true hs, ↓reduceIte]

theorem follow_Rstop (h : reps.find? (fun q => (q.1 ++ q.2).isPerm comp) = some (e, l))
    (na : ¬ ∀ u ∈ P.res a, u ∈ e) (ha : ∀ u ∈ P.res a, u ∈ l) (hs : s ∉ l) :
    follow P reps a s (fuel + 1) C comp lo hi = (maxL (locs P e), lo, hi) := by
  simp only [follow, h, eq_false na, eq_true ha, eq_false hs, ↓reduceIte]

theorem follow_split (h : reps.find? (fun q => (q.1 ++ q.2).isPerm comp) = some (e, l))
    (na : ¬ ∀ u ∈ P.res a, u ∈ e) (nb : ¬ ∀ u ∈ P.res a, u ∈ l) :
    follow P reps a s (fuel + 1) C comp lo hi = (0, lo, hi) := by
  simp only [follow, h, eq_false na, eq_false nb, ↓reduceIte]

theorem lookup (det : Det reps) {early late : List Nat} (mem : (early, late) ∈ reps)
    (perm : (early ++ late).Perm comp) :
    reps.find? (fun q => (q.1 ++ q.2).isPerm comp) = some (early, late) := by
  cases h : reps.find? (fun q => (q.1 ++ q.2).isPerm comp) with
  | none =>
    have := List.find?_eq_none.mp h (early, late) mem
    exact absurd (List.isPerm_iff.mpr perm) (by simpa using this)
  | some q =>
    have m := List.mem_of_find?_eq_some h
    have t := List.find?_some h
    have pq : (q.1 ++ q.2).Perm comp := List.isPerm_iff.mp t
    rw [det q m (early, late) mem (pq.trans perm.symm)]

theorem child_spec (r : List Nat → Nat) (C live : List Nat) (x : Nat) (h : x ∈ live) :
    ∃ c, (components r C live).find? (fun c => decide (x ∈ c)) = some c ∧
      c ∈ components r C live ∧ x ∈ c := by
  have perm := ComponentFold.components_perm r C live
  obtain ⟨c0, m0, x0⟩ := List.mem_flatten.mp (perm.mem_iff.mpr h)
  obtain ⟨c, hc⟩ := find_exists (components r C live) (fun c => decide (x ∈ c)) c0 m0 (by simpa using x0)
  exact ⟨c, hc, List.mem_of_find?_eq_some hc, by simpa using List.find?_some hc⟩

theorem child_eq {r : List Nat → Nat} {live c : List Nat} {x : Nat}
    (h : (components r C live).find? (fun c => decide (x ∈ c)) = some c) : child r C live x = c := by
  unfold child
  rw [h]
  rfl

theorem mem_locs (l : List Nat) (c : Nat) :
    c ∈ locs P l ↔ ∃ u ∈ l, P.isRes u = true ∧ P.home u = c := by
  simp [locs, and_assoc]

/-! ### What the instance has to provide -/

/-- `Good C comp lo hi`: `comp` is the component of the minor with
contracted set `C` that holds the residents of the locations inside the
slot interval `[lo, hi)`. -/
structure World (P : Pub) (pos : Nat → Nat) (W thr n : Nat) (E : List Nat)
    (Sat : Nat → Nat → Prop) (Good : List Nat → List Nat → Nat → Nat → Prop) : Prop where
  resBound : ∀ u, P.isRes u = true → P.home u * W ≤ pos u ∧ pos u < P.home u * W + W
  resIs : ∀ a, ∀ u ∈ P.res a, P.isRes u = true ∧ P.home u = a
  lowIn : ∀ a, P.low a ∈ P.res a
  highIn : ∀ a, P.high a ∈ P.res a
  lowPos : ∀ a, pos (P.low a) = a * W
  highPos : ∀ a, pos (P.high a) + 1 = a * W + W
  resBig : ∀ a, (P.res a).Nodup ∧ thr < (P.res a).length
  inside : ∀ {C comp lo hi}, Good C comp lo hi → ∀ x ∈ comp, lo ≤ pos x ∧ pos x < hi
  whole : ∀ {C comp lo hi}, Good C comp lo hi → ∀ a, lo ≤ a * W → a * W + W ≤ hi →
    ∀ u ∈ P.res a, u ∈ comp
  sat : ∀ {C comp lo hi}, Good C comp lo hi → ∀ a, lo ≤ a * W → a * W + W ≤ hi →
    ∀ t, Sat t a → lo ≤ pos t → pos t < hi → t ∈ comp
  left : ∀ {C comp lo hi}, Good C comp lo hi → ∀ early late p a c,
    lo < p → p < hi → (early ++ late).Perm comp → (∀ x ∈ early, pos x < p) → (∀ x ∈ late, p ≤ pos x) →
    lo ≤ a * W → a * W + W ≤ p → c ∈ components P.r C early → P.low a ∈ c → Good C c lo p
  right : ∀ {C comp lo hi}, Good C comp lo hi → ∀ early late p a c,
    lo < p → p < hi → (early ++ late).Perm comp → (∀ x ∈ early, pos x < p) → (∀ x ∈ late, p ≤ pos x) →
    p ≤ a * W → a * W + W ≤ hi → c ∈ components P.r (early ++ C) late → P.low a ∈ c →
    Good (early ++ C) c p hi
  root : ∀ c ∈ components P.r [] E, ∀ a, a * W + W ≤ n → P.low a ∈ c → Good [] c 0 n

variable {pos : Nat → Nat} {W thr n : Nat} {E : List Nat} {Sat : Nat → Nat → Prop}
  {Good : List Nat → List Nat → Nat → Nat → Prop}

theorem res_pos (wd : World P pos W thr n E Sat Good) (a u : Nat) (hu : u ∈ P.res a) :
    a * W ≤ pos u ∧ pos u < a * W + W := by
  have h := wd.resIs a u hu
  have b := wd.resBound u h.1
  rw [h.2] at b
  exact b

theorem side {early late : List Nat} {p : Nat} (perm : (early ++ late).Perm comp)
    (eb : ∀ x ∈ early, pos x < p) (lb : ∀ x ∈ late, p ≤ pos x) (x : Nat) (hx : x ∈ comp) :
    (pos x < p → x ∈ early) ∧ (p ≤ pos x → x ∈ late) := by
  rcases List.mem_append.mp (perm.mem_iff.mpr hx) with h | h
  · exact ⟨fun _ => h, fun q => absurd (eb x h) (by omega)⟩
  · exact ⟨fun q => absurd (lb x h) (by omega), fun _ => h⟩

/-- A component with an intact location is large, so it was cut; the
cut is at some slot `p`. -/
theorem cut_of (wd : World P pos W thr n E Sat Good) (det : Det reps)
    (g : Good C comp lo hi) (a : Nat) (ia : lo ≤ a * W) (ib : a * W + W ≤ hi)
    (dn : Done P.r pos thr reps C comp) :
    ∃ early late p, reps.find? (fun q => (q.1 ++ q.2).isPerm comp) = some (early, late) ∧
      (early ++ late).Perm comp ∧ early ≠ [] ∧ late ≠ [] ∧
      (∀ x ∈ early, pos x < p) ∧ (∀ x ∈ late, p ≤ pos x) ∧ lo < p ∧ p < hi ∧
      (∀ c ∈ components P.r C early, Done P.r pos thr reps C c) ∧
      (∀ c ∈ components P.r (early ++ C) late, Done P.r pos thr reps (early ++ C) c) := by
  have big : thr < comp.length := by
    obtain ⟨nd, len⟩ := wd.resBig a
    have := nd.length_le_of_subset (fun u hu => wd.whole g a ia ib u hu)
    omega
  cases dn with
  | small sm => omega
  | cut early late mem ne nl perm ord d1 d2 =>
    obtain ⟨v, vl, vmin⟩ := argmin pos late nl
    refine ⟨early, late, pos v, lookup det mem perm, perm, ne, nl, fun x hx => ord x hx v vl, vmin,
      ?_, ?_, d1, d2⟩
    · obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil early ne
      have := (wd.inside g u (perm.subset (List.mem_append_left _ hu))).1
      have := ord u hu v vl
      omega
    · exact (wd.inside g v (perm.subset (List.mem_append_right _ vl))).2

theorem splitLoc_eq (wd : World P pos W thr n E Sat Good) {p c : Nat}
    (eb : ∀ x ∈ e, pos x < p) (lb : ∀ x ∈ l, p ≤ pos x) (h : splitLoc P e l = some c) :
    c * W < p ∧ p < c * W + W := by
  have m1 := List.mem_of_find?_eq_some h
  have m2 : c ∈ locs P l := by simpa using List.find?_some h
  obtain ⟨u, ue, ur, uh⟩ := (mem_locs e c).mp m1
  obtain ⟨v, vl, vr, vh⟩ := (mem_locs l c).mp m2
  have b1 := wd.resBound u ur
  have b2 := wd.resBound v vr
  rw [uh] at b1
  rw [vh] at b2
  have := eb u ue
  have := lb v vl
  omega

/-- A cut inside location `z` leaves the tracker at `z`. -/
theorem track (wd : World P pos W thr n E Sat Good) {p z : Nat}
    (eb : ∀ x ∈ e, pos x < p) (lb : ∀ x ∈ l, p ≤ pos x) (h1 : z * W < p) (h2 : p < z * W + W) :
    (splitLoc P e l).getD z = z := by
  cases h : splitLoc P e l with
  | none => rfl
  | some c =>
    obtain ⟨a1, a2⟩ := splitLoc_eq wd eb lb h
    simp only [Option.getD_some]
    exact loc_unique c z W p a1 a2 h1 h2

/-- A cut that visibly splits the residents of `z` sets the tracker. -/
theorem track_some (wd : World P pos W thr n E Sat Good) {p z t : Nat}
    (eb : ∀ x ∈ e, pos x < p) (lb : ∀ x ∈ l, p ≤ pos x) (h1 : z * W < p) (h2 : p < z * W + W)
    (m1 : z ∈ locs P e) (m2 : z ∈ locs P l) : (splitLoc P e l).getD t = z := by
  obtain ⟨c, hc⟩ := find_exists (locs P e) (fun c => decide (c ∈ locs P l)) z m1 (by simpa using m2)
  have hc' : splitLoc P e l = some c := hc
  obtain ⟨a1, a2⟩ := splitLoc_eq wd eb lb hc'
  rw [hc']
  simp only [Option.getD_some]
  exact loc_unique c z W p a1 a2 h1 h2

theorem low_loc (wd : World P pos W thr n E Sat Good) (z : Nat) (h : P.low z ∈ l) :
    z ∈ locs P l :=
  (mem_locs l z).mpr ⟨_, h, wd.resIs z _ (wd.lowIn z)⟩

theorem high_loc (wd : World P pos W thr n E Sat Good) (z : Nat) (h : P.high z ∈ l) :
    z ∈ locs P l :=
  (mem_locs l z).mpr ⟨_, h, wd.resIs z _ (wd.highIn z)⟩

/-! ### After the span is broken the destination stays in a tracker -/

/-- The destination `z` is above the home and the interval ends inside `z`. -/
theorem ext_hi (wd : World P pos W thr n E Sat Good) (det : Det reps) (a z s : Nat)
    (sa : Sat s a) (az : a * W + W ≤ z * W) (zq : z * W ≤ pos s) :
    ∀ fuel C comp lo hi loT, Good C comp lo hi → Done P.r pos thr reps C comp →
      lo ≤ a * W → pos s < hi → hi ≤ z * W + W →
      (follow P reps a s fuel C comp loT z).2.2 = z := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro C comp lo hi loT g dn ia qh hz
    obtain ⟨early, late, p, fnd, perm, neE, nl, eb, lb, lp, ph, d1, d2⟩ :=
      cut_of wd det g a ia (by omega) dn
    have sc : s ∈ comp := wd.sat g a ia (by omega) s sa (by omega) qh
    have rc := wd.whole g a ia (by omega)
    by_cases c1 : a * W + W ≤ p
    · have ha : ∀ u ∈ P.res a, u ∈ early := fun u hu =>
        (side perm eb lb u (rc u hu)).1 (by have := res_pos wd a u hu; omega)
      by_cases c2 : pos s < p
      · have hs := (side perm eb lb s sc).1 c2
        rw [follow_L fnd ha hs, track wd eb lb (by omega) (by omega)]
        obtain ⟨c, ce, cm, lc⟩ := child_spec P.r C early (P.low a) (ha _ (wd.lowIn a))
        rw [child_eq ce]
        exact ih C c lo p loT (wd.left g early late p a c lp ph perm eb lb ia c1 cm lc) (d1 c cm)
          ia c2 (by omega)
      · have hs : s ∉ early := fun m => by have := eb s m; omega
        rw [follow_Lstop fnd ha hs]
    · by_cases c3 : p ≤ a * W
      · have na : ¬ ∀ u ∈ P.res a, u ∈ early := fun h => by
          have := eb _ (h _ (wd.lowIn a))
          rw [wd.lowPos] at this
          omega
        have ha : ∀ u ∈ P.res a, u ∈ late := fun u hu =>
          (side perm eb lb u (rc u hu)).2 (by have := res_pos wd a u hu; omega)
        have hs := (side perm eb lb s sc).2 (by omega)
        rw [follow_R fnd na ha hs]
        obtain ⟨c, ce, cm, lc⟩ := child_spec P.r (early ++ C) late (P.low a) (ha _ (wd.lowIn a))
        rw [child_eq ce]
        exact ih (early ++ C) c p hi _
          (wd.right g early late p a c lp ph perm eb lb c3 (by omega) cm lc) (d2 c cm) c3 qh hz
      · have na : ¬ ∀ u ∈ P.res a, u ∈ early := fun h => by
          have := eb _ (h _ (wd.highIn a))
          have := wd.highPos a
          omega
        have nb : ¬ ∀ u ∈ P.res a, u ∈ late := fun h => by
          have := lb _ (h _ (wd.lowIn a))
          rw [wd.lowPos] at this
          omega
        rw [follow_split fnd na nb]

/-- The destination `z` is below the home and the interval starts inside `z`. -/
theorem ext_lo (wd : World P pos W thr n E Sat Good) (det : Det reps) (a z s : Nat)
    (sa : Sat s a) (za : z * W + W ≤ a * W) (qz : pos s < z * W + W) :
    ∀ fuel C comp lo hi hiT, Good C comp lo hi → Done P.r pos thr reps C comp →
      z * W ≤ lo → lo ≤ pos s → a * W + W ≤ hi →
      (follow P reps a s fuel C comp z hiT).2.1 = z := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro C comp lo hi hiT g dn zl lq ib
    obtain ⟨early, late, p, fnd, perm, neE, nl, eb, lb, lp, ph, d1, d2⟩ :=
      cut_of wd det g a (by omega) ib dn
    have sc : s ∈ comp := wd.sat g a (by omega) ib s sa lq (by omega)
    have rc := wd.whole g a (by omega) ib
    by_cases c1 : p ≤ a * W
    · have na : ¬ ∀ u ∈ P.res a, u ∈ early := fun h => by
        have := eb _ (h _ (wd.lowIn a))
        rw [wd.lowPos] at this
        omega
      have ha : ∀ u ∈ P.res a, u ∈ late := fun u hu =>
        (side perm eb lb u (rc u hu)).2 (by have := res_pos wd a u hu; omega)
      by_cases c2 : p ≤ pos s
      · have hs := (side perm eb lb s sc).2 c2
        rw [follow_R fnd na ha hs, track wd eb lb (by omega) (by omega)]
        obtain ⟨c, ce, cm, lc⟩ := child_spec P.r (early ++ C) late (P.low a) (ha _ (wd.lowIn a))
        rw [child_eq ce]
        exact ih (early ++ C) c p hi hiT
          (wd.right g early late p a c lp ph perm eb lb c1 ib cm lc) (d2 c cm) (by omega) c2 ib
      · have hs : s ∉ late := fun m => by have := lb s m; omega
        rw [follow_Rstop fnd na ha hs]
    · by_cases c3 : a * W + W ≤ p
      · have ha : ∀ u ∈ P.res a, u ∈ early := fun u hu =>
          (side perm eb lb u (rc u hu)).1 (by have := res_pos wd a u hu; omega)
        have hs := (side perm eb lb s sc).1 (by omega)
        rw [follow_L fnd ha hs]
        obtain ⟨c, ce, cm, lc⟩ := child_spec P.r C early (P.low a) (ha _ (wd.lowIn a))
        rw [child_eq ce]
        exact ih C c lo p _ (wd.left g early late p a c lp ph perm eb lb (by omega) c3 cm lc) (d1 c cm)
          zl lq c3
      · have na : ¬ ∀ u ∈ P.res a, u ∈ early := fun h => by
          have := eb _ (h _ (wd.highIn a))
          have := wd.highPos a
          omega
        have nb : ¬ ∀ u ∈ P.res a, u ∈ late := fun h => by
          have := lb _ (h _ (wd.lowIn a))
          rw [wd.lowPos] at this
          omega
        rw [follow_split fnd na nb]

/-! ### One satellite of every pair is decoded -/

theorem sib_mul (x y D W : Nat) (sib : x / D + 1 = y / D) : x * W + W ≤ y * W := by
  have xy : x < y := by
    by_cases h : x < y
    · exact h
    · have := Nat.div_le_div_right (c := D) (Nat.le_of_not_lt h)
      omega
  have := Nat.mul_le_mul_right W (show x + 1 ≤ y from xy)
  rw [Nat.succ_mul] at this
  exact this

/-- The candidates `R` contain the location `z`, the first of them up
to the scale `D`. -/
def Hit (D : Nat) (R : Nat × Nat × Nat) (z : Nat) : Prop :=
  R.1 / D = z / D ∨ R.2.1 = z ∨ R.2.2 = z

theorem pair (wd : World P pos W thr n E Sat Good) (det : Det reps) (x y s s' D : Nat)
    (sib : x / D + 1 = y / D) (sx : Sat s x) (sy : Sat s' y)
    (q1 : y * W ≤ pos s) (q2 : pos s < y * W + W)
    (q3 : x * W ≤ pos s') (q4 : pos s' < x * W + W) :
    ∀ fuel C comp lo hi loT hiT loT' hiT', Good C comp lo hi → Done P.r pos thr reps C comp →
      lo ≤ x * W → y * W + W ≤ hi → comp.length ≤ fuel →
      Hit D (follow P reps x s fuel C comp loT hiT) y ∨
        Hit D (follow P reps y s' fuel C comp loT' hiT') x := by
  have xyW := sib_mul x y D W sib
  intro fuel
  induction fuel with
  | zero =>
    intro C comp lo hi _ _ _ _ g _ ix iy len
    have := wd.whole g x ix (by omega) _ (wd.lowIn x)
    cases comp with
    | nil => simp at this
    | cons => simp at len
  | succ fuel ih =>
    intro C comp lo hi loT hiT loT' hiT' g dn ix iy len
    obtain ⟨early, late, p, fnd, perm, neE, nl, eb, lb, lp, ph, d1, d2⟩ :=
      cut_of wd det g x ix (by omega) dn
    have rx := wd.whole g x ix (by omega)
    have ry := wd.whole g y (by omega) iy
    have sc : s ∈ comp := wd.sat g x ix (by omega) s sx (by omega) (by omega)
    have sc' : s' ∈ comp := wd.sat g y (by omega) iy s' sy (by omega) (by omega)
    have shrinkE : ∀ c ∈ components P.r C early, c.length ≤ fuel := fun c hc => by
      have h1 := component_length (r := P.r) C early c hc
      have h2 := perm.length_eq
      have h3 : 0 < late.length := List.length_pos_iff.mpr nl
      rw [List.length_append] at h2
      omega
    have shrinkL : ∀ c ∈ components P.r (early ++ C) late, c.length ≤ fuel := fun c hc => by
      have h1 := component_length (r := P.r) (early ++ C) late c hc
      have h2 := perm.length_eq
      have h3 : 0 < early.length := List.length_pos_iff.mpr neE
      rw [List.length_append] at h2
      omega
    by_cases c1 : y * W + W ≤ p
    · -- both locations stay on the early side
      have hx : ∀ u ∈ P.res x, u ∈ early := fun u hu =>
        (side perm eb lb u (rx u hu)).1 (by have := res_pos wd x u hu; omega)
      have hy : ∀ u ∈ P.res y, u ∈ early := fun u hu =>
        (side perm eb lb u (ry u hu)).1 (by have := res_pos wd y u hu; omega)
      have hs := (side perm eb lb s sc).1 (by omega)
      have hs' := (side perm eb lb s' sc').1 (by omega)
      rw [follow_L fnd hx hs, follow_L fnd hy hs']
      obtain ⟨c, ce, cm, lc⟩ := child_spec P.r C early (P.low x) (hx _ (wd.lowIn x))
      have gc := wd.left g early late p x c lp ph perm eb lb ix (by omega) cm lc
      have ly : P.low y ∈ c := wd.whole gc y (by omega) c1 _ (wd.lowIn y)
      have ce' := find_agree _ _ (fun c => decide (P.low y ∈ c)) c ce (fun c' hc' q => by
        have gy := wd.left g early late p y c' lp ph perm eb lb (by omega) c1 hc' (by simpa using q)
        simpa using wd.whole gy x ix (by omega) _ (wd.lowIn x)) (by simpa using ly)
      rw [child_eq ce, child_eq ce']
      exact ih C c lo p _ _ _ _ gc (d1 c cm) ix c1 (shrinkE c cm)
    · by_cases c2 : p ≤ x * W
      · -- both stay on the late side
        have nx : ¬ ∀ u ∈ P.res x, u ∈ early := fun h => by
          have := eb _ (h _ (wd.lowIn x))
          rw [wd.lowPos] at this
          omega
        have ny : ¬ ∀ u ∈ P.res y, u ∈ early := fun h => by
          have := eb _ (h _ (wd.lowIn y))
          rw [wd.lowPos] at this
          omega
        have hx : ∀ u ∈ P.res x, u ∈ late := fun u hu =>
          (side perm eb lb u (rx u hu)).2 (by have := res_pos wd x u hu; omega)
        have hy : ∀ u ∈ P.res y, u ∈ late := fun u hu =>
          (side perm eb lb u (ry u hu)).2 (by have := res_pos wd y u hu; omega)
        have hs := (side perm eb lb s sc).2 (by omega)
        have hs' := (side perm eb lb s' sc').2 (by omega)
        rw [follow_R fnd nx hx hs, follow_R fnd ny hy hs']
        obtain ⟨c, ce, cm, lc⟩ := child_spec P.r (early ++ C) late (P.low x) (hx _ (wd.lowIn x))
        have gc := wd.right g early late p x c lp ph perm eb lb c2 (by omega) cm lc
        have ly : P.low y ∈ c := wd.whole gc y (by omega) iy _ (wd.lowIn y)
        have ce' := find_agree _ _ (fun c => decide (P.low y ∈ c)) c ce (fun c' hc' q => by
          have gy := wd.right g early late p y c' lp ph perm eb lb (by omega) iy hc' (by simpa using q)
          simpa using wd.whole gy x c2 (by omega) _ (wd.lowIn x)) (by simpa using ly)
        rw [child_eq ce, child_eq ce']
        exact ih (early ++ C) c p hi _ _ _ _ gc (d2 c cm) c2 iy (shrinkL c cm)
      · -- this cut breaks the span from `x` to `y`
        have hW : 0 < W := Nat.pos_of_ne_zero (fun h => by subst h; omega)
        obtain ⟨cb1, cb2⟩ := CutDecoder.between x y W p hW (by omega) (by omega)
        have dx := Nat.div_le_div_right (c := D) cb1
        have dy := Nat.div_le_div_right (c := D) cb2
        have pe := Nat.div_add_mod p W
        have pm := Nat.mod_lt p hW
        rw [Nat.mul_comm] at pe
        by_cases hc : p / W / D = y / D
        · -- the cut is in the half of `y`: decode the satellite of `x`
          left
          have cx : x + 1 ≤ p / W := by
            by_cases h : x + 1 ≤ p / W
            · exact h
            · have : p / W = x := by omega
              rw [this] at hc
              omega
          have xp : x * W + W ≤ p := by
            have := Nat.mul_le_mul_right W cx
            rw [Nat.succ_mul] at this
            omega
          have hx : ∀ u ∈ P.res x, u ∈ early := fun u hu =>
            (side perm eb lb u (rx u hu)).1 (by have := res_pos wd x u hu; omega)
          have hyL : P.high y ∈ late :=
            (side perm eb lb _ (ry _ (wd.highIn y))).2 (by have := wd.highPos (pos := pos) y; omega)
          by_cases c4 : pos s < p
          · have hs := (side perm eb lb s sc).1 c4
            have lyE : P.low y ∈ early :=
              (side perm eb lb _ (ry _ (wd.lowIn y))).1 (by rw [wd.lowPos]; omega)
            rw [follow_L fnd hx hs,
              track_some wd eb lb (by omega) (by omega) (low_loc wd y lyE) (high_loc wd y hyL)]
            obtain ⟨c, ce, cm, lc⟩ := child_spec P.r C early (P.low x) (hx _ (wd.lowIn x))
            rw [child_eq ce]
            exact Or.inr (Or.inr (ext_hi wd det x y s sx xyW q1 fuel C c lo p loT
              (wd.left g early late p x c lp ph perm eb lb ix xp cm lc) (d1 c cm) ix c4 (by omega)))
          · have hs : s ∉ early := fun m => by have := eb s m; omega
            rw [follow_Lstop fnd hx hs]
            refine Or.inl ?_
            have m1 : minL (locs P late) ≤ y := minL_le _ _ (high_loc wd y hyL)
            have m2 : p / W ≤ minL (locs P late) := by
              refine le_minL _ _ (fun h => by have := high_loc wd y hyL; rw [h] at this; simp at this) ?_
              intro u hu
              obtain ⟨v, vl, vr, vh⟩ := (mem_locs late u).mp hu
              have b := wd.resBound v vr
              rw [vh] at b
              have := lb v vl
              have lt : p < W * (u + 1) := by rw [Nat.mul_succ, Nat.mul_comm]; omega
              have := Nat.div_lt_of_lt_mul lt
              omega
            have e1 := Nat.div_le_div_right (c := D) m1
            have e2 := Nat.div_le_div_right (c := D) m2
            show minL (locs P late) / D = y / D
            omega
        · -- the cut is in the half of `x`: decode the satellite of `y`
          right
          have cy : p / W + 1 ≤ y := by
            by_cases h : p / W + 1 ≤ y
            · exact h
            · have : p / W = y := by omega
              rw [this] at hc
              exact absurd rfl hc
          have py : p ≤ y * W := by
            have := Nat.mul_le_mul_right W cy
            rw [Nat.succ_mul] at this
            omega
          have ny : ¬ ∀ u ∈ P.res y, u ∈ early := fun h => by
            have := eb _ (h _ (wd.lowIn y))
            rw [wd.lowPos] at this
            omega
          have hy : ∀ u ∈ P.res y, u ∈ late := fun u hu =>
            (side perm eb lb u (ry u hu)).2 (by have := res_pos wd y u hu; omega)
          have lxE : P.low x ∈ early :=
            (side perm eb lb _ (rx _ (wd.lowIn x))).1 (by rw [wd.lowPos]; omega)
          by_cases c4 : p ≤ pos s'
          · have hs := (side perm eb lb s' sc').2 c4
            have hxL : P.high x ∈ late :=
              (side perm eb lb _ (rx _ (wd.highIn x))).2
                (by have := wd.highPos (pos := pos) x; omega)
            rw [follow_R fnd ny hy hs,
              track_some wd eb lb (by omega) (by omega) (low_loc wd x lxE) (high_loc wd x hxL)]
            obtain ⟨c, ce, cm, lc⟩ :=
              child_spec P.r (early ++ C) late (P.low y) (hy _ (wd.lowIn y))
            rw [child_eq ce]
            exact Or.inr (Or.inl (ext_lo wd det y x s' sy xyW q4 fuel (early ++ C) c p hi hiT'
              (wd.right g early late p y c lp ph perm eb lb py iy cm lc) (d2 c cm) (by omega) c4 iy))
          · have hs : s' ∉ late := fun m => by have := lb s' m; omega
            rw [follow_Rstop fnd ny hy hs]
            refine Or.inl ?_
            have m1 : x ≤ maxL (locs P early) := le_maxL _ _ (low_loc wd x lxE)
            have m2 : maxL (locs P early) ≤ p / W := by
              refine maxL_le _ _ ?_
              intro u hu
              obtain ⟨v, vl, vr, vh⟩ := (mem_locs early u).mp hu
              have b := wd.resBound v vr
              rw [vh] at b
              have := eb v vl
              exact (Nat.le_div_iff_mul_le hW).mpr (by omega)
            have e1 := Nat.div_le_div_right (c := D) m1
            have e2 := Nat.div_le_div_right (c := D) m2
            show maxL (locs P early) / D = x / D
            omega

/-! ### From the root -/

/-- The three candidate locations for the satellite `s` with home `a`. -/
def cands (P : Pub) (reps : List (List Nat × List Nat)) (E : List Nat) (a s : Nat) :
    Nat × Nat × Nat :=
  follow P reps a s E.length [] (child P.r [] E (P.low a)) 0 0

theorem pair_top (wd : World P pos W thr n E Sat Good) (det : Det reps)
    (valid : Valid P.r pos thr reps E) (x y s s' D : Nat)
    (sib : x / D + 1 = y / D) (sx : Sat s x) (sy : Sat s' y)
    (q1 : y * W ≤ pos s) (q2 : pos s < y * W + W)
    (q3 : x * W ≤ pos s') (q4 : pos s' < x * W + W)
    (yn : y * W + W ≤ n) (lx : P.low x ∈ E) :
    Hit D (cands P reps E x s) y ∨ Hit D (cands P reps E y s') x := by
  have xyW := sib_mul x y D W sib
  obtain ⟨c, ce, cm, lc⟩ := child_spec P.r [] E (P.low x) lx
  have gc := wd.root c cm x (by omega) lc
  have ly : P.low y ∈ c := wd.whole gc y (Nat.zero_le _) yn _ (wd.lowIn y)
  have ce' := find_agree _ _ (fun c => decide (P.low y ∈ c)) c ce (fun c' hc' q => by
    have gy := wd.root c' hc' y yn (by simpa using q)
    simpa using wd.whole gy x (Nat.zero_le _) (by omega) _ (wd.lowIn x)) (by simpa using ly)
  unfold cands
  rw [child_eq ce, child_eq ce']
  exact pair wd det x y s s' D sib sx sy q1 q2 q3 q4 E.length [] c 0 n 0 0 0 0 gc (valid c cm)
    (Nat.zero_le _) yn (component_length [] E c cm)

end LinearMatroid.CutFollow
