import LinearMatroid.PermCount
import LinearMatroid.DecodeBound

/-!
Counting tools for the cut barrier, free of matroids.

* `seqs A k`: all lists of length `k` over `A`.
* `prod Os`: all ways to pick one element from each list of `Os`.
* `expand`: the advice table.  An entry below `3` is a choice among
  three candidates, an entry `3 + b` is a bit index written out.  A
  table with at most `H` written bit indices is the expansion of a
  word over four symbols and a word of `H` bit indices, so there are
  at most `4 ^ N * d ^ H` such tables.
* `fact_add`: `(a + b)! ≤ 2 ^ (a + b) * a! * b!`.
* `half`: if every element that fails a test has a partner that passes
  it, and partners are distinct, at most half of the elements fail.
-/
namespace LinearMatroid.CutCount

open PermCount

/-! ### Words -/

def seqs {α : Type} (A : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => A.flatMap (fun a => (seqs A k).map (a :: ·))

theorem seqs_length {α : Type} (A : List α) (k : Nat) : (seqs A k).length = A.length ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [seqs]
    rw [DecodeBound.flatMap_length _ (A.length ^ k) _ (fun a _ => by simp [ih]), Nat.pow_succ,
      Nat.mul_comm]

theorem seqs_mem {α : Type} (A : List α) (l : List α) (h : ∀ x ∈ l, x ∈ A) :
    l ∈ seqs A l.length := by
  induction l with
  | nil => simp [seqs]
  | cons a l ih =>
    simp only [List.length_cons, seqs, List.mem_flatMap, List.mem_map]
    exact ⟨a, h a (by simp), l, ih (fun x hx => h x (by simp [hx])), rfl⟩

/-! ### Products -/

def prod {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | A :: R => A.flatMap (fun a => (prod R).map (a :: ·))

theorem prod_length {α : Type} (A : List α) (R : List (List α)) :
    (prod (A :: R)).length = A.length * (prod R).length := by
  simp only [prod]
  rw [DecodeBound.flatMap_length _ (prod R).length _ (fun a _ => by simp)]

theorem prod_spec (Os : List (List (List Nat))) (z : List (List Nat)) (h : z ∈ prod Os) :
    z.length = Os.length ∧ ∀ i, i < Os.length → z.getD i [] ∈ Os.getD i [] := by
  induction Os generalizing z with
  | nil =>
    simp only [prod, List.mem_singleton] at h
    subst h
    simp
  | cons A R ih =>
    simp only [prod, List.mem_flatMap, List.mem_map] at h
    obtain ⟨a, ha, z', hz', rfl⟩ := h
    obtain ⟨l, g⟩ := ih z' hz'
    refine ⟨by simp [l], fun i hi => ?_⟩
    cases i with
    | zero => simpa using ha
    | succ i => simpa using g i (by simpa using hi)

theorem prod_bound {α : Type} (Os : List (List α)) (c q : Nat)
    (h : ∀ A ∈ Os, c ≤ q * A.length) : c ^ Os.length ≤ q ^ Os.length * (prod Os).length := by
  induction Os with
  | nil => simp [prod]
  | cons A R ih =>
    have a1 := ih (fun B hB => h B (by simp [hB]))
    have a2 := h A (by simp)
    have := Nat.mul_le_mul a1 a2
    rw [prod_length, List.length_cons, Nat.pow_succ, Nat.pow_succ]
    have e : q ^ R.length * (prod R).length * (q * A.length) =
        q ^ R.length * q * (A.length * (prod R).length) := by
      simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    rw [e] at this
    exact this

theorem prod_nodup {α : Type} (Os : List (List α)) (h : ∀ A ∈ Os, A.Nodup) :
    (prod Os).Nodup := by
  induction Os with
  | nil => simp [prod]
  | cons A R ih =>
    have nr := ih (fun B hB => h B (by simp [hB]))
    have na := h A (by simp)
    simp only [prod]
    refine flatMap_nodup _ _ (fun a _ => ?_) ?_
    · exact List.pairwise_map.mpr (List.Pairwise.imp (fun h e => h (List.cons.inj e).2) nr)
    · refine List.Pairwise.imp ?_ na
      intro a b ne x hx hx'
      simp only [List.mem_map] at hx hx'
      obtain ⟨u, _, rfl⟩ := hx
      obtain ⟨v, _, e⟩ := hx'
      exact ne (List.cons.inj e).1.symm

/-! ### Advice tables -/

def expand : List Nat → List Nat → List Nat
  | [], _ => []
  | c :: sym, big =>
    if c < 3 then c :: expand sym big else (3 + big.headD 0) :: expand sym big.tail

theorem expand_spec (T pad : List Nat) :
    expand (T.map (fun v => min v 3))
      ((T.filter (fun v => decide (3 ≤ v))).map (fun v => v - 3) ++ pad) = T := by
  induction T with
  | nil => rfl
  | cons v T ih =>
    by_cases h : v < 3
    · have e : min v 3 = v := by omega
      have f : decide (3 ≤ v) = false := decide_eq_false (by omega)
      simp only [List.map_cons, List.filter_cons, f, Bool.false_eq_true, ↓reduceIte, expand, e, h,
        ih]
    · have e : min v 3 = 3 := by omega
      have f : decide (3 ≤ v) = true := decide_eq_true (by omega)
      have g : 3 + (v - 3) = v := by omega
      simp only [List.map_cons, List.filter_cons, f, ↓reduceIte, expand, e, Nat.lt_irrefl,
        List.cons_append, List.headD_cons, List.tail_cons, ih, g]

/-- All advice tables of length `N` with at most `H` written bit indices. -/
def advs (N H d : Nat) : List (List Nat) :=
  (seqs (List.range 4) N).flatMap (fun sym => (seqs (List.range d) H).map (expand sym))

theorem advs_length (N H d : Nat) : (advs N H d).length = 4 ^ N * d ^ H := by
  unfold advs
  rw [DecodeBound.flatMap_length _ (d ^ H) _ (fun a _ => by simp [seqs_length]), seqs_length,
    List.length_range]

theorem advs_mem (N H d : Nat) (hd : 0 < d) (T : List Nat) (len : T.length = N)
    (small : ∀ v ∈ T, v < 3 + d) (few : (T.filter (fun v => decide (3 ≤ v))).length ≤ H) :
    T ∈ advs N H d := by
  unfold advs
  refine List.mem_flatMap.mpr ⟨T.map (fun v => min v 3), ?_, ?_⟩
  · have := seqs_mem (List.range 4) (T.map (fun v => min v 3)) (by
      intro x hx
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr (by omega))
    rw [List.length_map, len] at this
    exact this
  · refine List.mem_map.mpr
      ⟨(T.filter (fun v => decide (3 ≤ v))).map (fun v => v - 3) ++
        List.replicate (H - (T.filter (fun v => decide (3 ≤ v))).length) 0, ?_, expand_spec T _⟩
    have := seqs_mem (List.range d)
      ((T.filter (fun v => decide (3 ≤ v))).map (fun v => v - 3) ++
        List.replicate (H - (T.filter (fun v => decide (3 ≤ v))).length) 0) (by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
        have := small v (List.mem_filter.mp hv).1
        exact List.mem_range.mpr (by omega)
      · rw [(List.mem_replicate.mp hx).2]
        exact List.mem_range.mpr hd)
    rw [List.length_append, List.length_map, List.length_replicate] at this
    have e : (T.filter (fun v => decide (3 ≤ v))).length +
        (H - (T.filter (fun v => decide (3 ≤ v))).length) = H := by omega
    rw [e] at this
    exact this

/-! ### Binomials -/

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem fact_add : ∀ n a b, a + b = n → fact n ≤ 2 ^ n * fact a * fact b := by
  intro n
  induction n with
  | zero =>
    intro a b h
    have : a = 0 := by omega
    have : b = 0 := by omega
    subst a
    subst b
    exact Nat.le_refl _
  | succ n ih =>
    intro a b h
    cases a with
    | zero =>
      have : b = n + 1 := by omega
      subst this
      have := Nat.le_mul_of_pos_left (fact (n + 1)) (show 0 < 2 ^ (n + 1) * fact 0 from
        Nat.mul_pos (Nat.pow_pos (by omega)) (fact_pos 0))
      exact this
    | succ a =>
      cases b with
      | zero =>
        have : a + 1 = n + 1 := by omega
        rw [this]
        have := Nat.le_mul_of_pos_left (fact (n + 1)) (show 0 < 2 ^ (n + 1) from
          Nat.pow_pos (by omega))
        simpa [fact] using this
      | succ b =>
        have h1 := ih a (b + 1) (by omega)
        have h2 := ih (a + 1) b (by omega)
        have g1 := Nat.mul_le_mul_left (a + 1) h1
        have g2 := Nat.mul_le_mul_left (b + 1) h2
        have f0 : fact (n + 1) = (n + 1) * fact n := rfl
        have fa : fact (a + 1) = (a + 1) * fact a := rfl
        have fb : fact (b + 1) = (b + 1) * fact b := rfl
        have e : (n + 1) * fact n = (a + 1) * fact n + (b + 1) * fact n := by
          rw [← Nat.add_mul]
          congr 1
          omega
        have t1 : (a + 1) * (2 ^ n * fact a * fact (b + 1)) =
            2 ^ n * fact (a + 1) * fact (b + 1) := by
          rw [fa]
          simp only [Nat.mul_left_comm, Nat.mul_assoc]
        have t2 : (b + 1) * (2 ^ n * fact (a + 1) * fact b) =
            2 ^ n * fact (a + 1) * fact (b + 1) := by
          rw [fb]
          simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
        have t3 : 2 ^ (n + 1) * fact (a + 1) * fact (b + 1) =
            2 * (2 ^ n * fact (a + 1) * fact (b + 1)) := by
          rw [Nat.pow_succ]
          simp only [Nat.mul_comm, Nat.mul_assoc]
        rw [t1] at g1
        rw [t2] at g2
        rw [f0, e, t3]
        omega

/-! ### At most half fail -/

theorem filter_split {α : Type} (S : List α) (p : α → Bool) :
    (S.filter p).length + (S.filter (fun t => !p t)).length = S.length := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    cases h : p a <;> simp [h] <;> omega

theorem half (S : List Nat) (nd : S.Nodup) (p : Nat → Bool) (mu nu : Nat → Nat)
    (inj : ∀ t ∈ S, ∀ t' ∈ S, mu t = mu t' → t = t')
    (h : ∀ t ∈ S, p t = false → ∃ t' ∈ S, p t' = true ∧ nu t' = mu t) :
    2 * (S.filter (fun t => !p t)).length ≤ S.length := by
  have sub : (S.filter (fun t => !p t)).map mu ⊆ (S.filter p).map nu := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    obtain ⟨tS, tp⟩ := List.mem_filter.mp ht
    obtain ⟨t', t'S, pt', e⟩ := h t tS (by simpa using tp)
    exact List.mem_map.mpr ⟨t', List.mem_filter.mpr ⟨t'S, pt'⟩, e⟩
  have ndm : ((S.filter (fun t => !p t)).map mu).Nodup := by
    refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ (nd.filter _))
    intro a b ha hb ne e
    exact ne (inj a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 e)
  have le := ndm.length_le_of_subset sub
  rw [List.length_map, List.length_map] at le
  have := filter_split S p
  omega

/-! ### A list is the table of its entries -/

theorem eq_table {α : Type} (l : List α) (dflt : α) :
    l = (List.range l.length).map (fun i => l.getD i dflt) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

end LinearMatroid.CutCount
