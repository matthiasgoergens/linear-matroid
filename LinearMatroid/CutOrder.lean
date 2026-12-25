import LinearMatroid.CutBound
import LinearMatroid.CutWorld

/-!
The order facts of the cut-barrier family that the matroid side needs.

* `order`: a public winner is lighter than every public loser whose
  home is not earlier.  This is the hypothesis of `HomeQuota.wins` and
  `HomeQuota.prefix_tight`, so the set `B` of winners is the optimum
  for every valid input.
* `pos_inj`, `pos_lt`: the weights are a bijection onto the slots.
-/
namespace LinearMatroid.CutOrder

open CutFollow CutFamily CutBound

variable {d s : Nat} {z : List (List Nat)}

/-- Every satellite label is `sl blk i` for a unique block and index. -/
theorem sat_repr (hd : 0 < d) (u : Nat) (hu : u < n d s) (st : isSat d s u = true) :
    ∃ blk i, blk < L d * s ∧ i < d ∧ u = sl d s blk i := by
  have hm : m d s = d * s := rfl
  have hW := W_eq (d := d) (s := s)
  have bounds : 4 * m d s ≤ u % W d s ∧ u % W d s < 5 * m d s := of_decide_eq_true st
  have aL : u / W d s < L d := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hu)
  have ks : (u % W d s - 4 * m d s) / d < s := Nat.div_lt_of_lt_mul (by omega)
  have e1 := Nat.div_add_mod u (W d s)
  have e2 := Nat.div_add_mod (u % W d s - 4 * m d s) d
  rw [Nat.mul_comm] at e1 e2
  obtain ⟨c1, c2⟩ := dm (u / W d s) s _ ks
  refine ⟨u / W d s * s + (u % W d s - 4 * m d s) / d, (u % W d s - 4 * m d s) % d, ?_,
    Nat.mod_lt _ hd, ?_⟩
  · have := Nat.mul_le_mul_right s (show u / W d s + 1 ≤ L d from aL)
    rw [Nat.succ_mul] at this
    omega
  · unfold sl
    rw [c1, c2]
    omega

theorem sl_off (hs : 0 < s) (blk i : Nat) (hi : i < d) :
    off d s (sl d s blk i) = 4 * m d s + (blk % s * d + i) := by
  have kl := kd_lt (d := d) (Nat.mod_lt blk hs) hi
  exact (lab_spec (d := d) (s := s) (blk / s) _ (by rw [W_eq]; omega)).2

theorem winner_sl (hs : 0 < s) (blk i : Nat) (hi : i < d) :
    winner d s (sl d s blk i) = decide (i < (lowBits d (blk / s)).length) := by
  obtain ⟨e0, e1, e2⟩ := sl_spec (d := d) hs blk i hi
  have o := sl_off (d := d) hs blk i hi
  obtain ⟨_, q2⟩ := dm (blk % s) d i hi
  unfold winner
  rw [o, e0, e1, e2, q2, decide_eq_false (by omega)]
  rfl

/-- Winners sit below the resident losers of their home, losers above
its resident winners. -/
theorem pos_side (hd : 0 < d) (hs : 0 < s) (ok : Ok d s z) (u : Nat) (hu : u < n d s) :
    (winner d s u = true → pos d s z u < home d s u * W d s + 4 * m d s) ∧
      (winner d s u = false → home d s u * W d s + 5 * m d s ≤ pos d s z u) := by
  have hW := W_eq (d := d) (s := s)
  have mp := mpos hd hs
  cases st : isSat d s u with
  | false =>
    have e1 := Nat.div_add_mod u (W d s)
    rw [Nat.mul_comm] at e1
    have ns : ¬ (4 * m d s ≤ u % W d s ∧ u % W d s < 5 * m d s) := of_decide_eq_false st
    rw [pos_res z u st]
    unfold winner home off
    rw [st]
    simp only [Bool.false_and, Bool.or_false, decide_eq_true_eq, decide_eq_false_iff_not]
    constructor <;> intro h <;> omega
  | true =>
    obtain ⟨blk, i, hb, hi, rfl⟩ := sat_repr hd u hu st
    obtain ⟨_, e1, _⟩ := sl_spec (d := d) hs blk i hi
    obtain ⟨_, ks, _⟩ := blk_coords hs blk hb
    have bd := block_lt ok hs blk hb i hi
    have kb := kd_lt (d := d) ks bd
    have sd := block_side ok hs blk hb i hi
    rw [winner_sl hs blk i hi, sl_pos hs z blk i hi, e1]
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    have hD : 0 < 2 ^ ((z.getD blk []).getD i 0) := Nat.pow_pos (by omega)
    constructor
    · intro h
      obtain ⟨n1, le, _, _⟩ := nbr_low _ _ (sd.mp h)
      have := Nat.mul_le_mul_right (W d s)
        (show nbr (blk / s) ((z.getD blk []).getD i 0) + 1 ≤ blk / s by omega)
      rw [Nat.succ_mul] at this
      omega
    · intro h
      obtain ⟨n1, _, _⟩ := nbr_high _ _ (fun c => h (sd.mpr c))
      have := Nat.mul_le_mul_right (W d s)
        (show blk / s + 1 ≤ nbr (blk / s) ((z.getD blk []).getD i 0) by omega)
      rw [Nat.succ_mul] at this
      omega

/-- The hypothesis `order` of `HomeQuota.wins`. -/
theorem order (hd : 0 < d) (hs : 0 < s) (ok : Ok d s z) (x : Nat) (xb : x ∈ B d s) (y : Nat)
    (ye : y ∈ E d s) (yb : y ∉ B d s) (le : home d s x ≤ home d s y) :
    pos d s z x < pos d s z y := by
  obtain ⟨xe, xw⟩ := List.mem_filter.mp xb
  have yw : winner d s y = false := by
    cases h : winner d s y with
    | false => rfl
    | true => exact absurd (List.mem_filter.mpr ⟨ye, h⟩) yb
  have a := (pos_side hd hs ok x (List.mem_range.mp xe)).1 xw
  have b := (pos_side hd hs ok y (List.mem_range.mp ye)).2 yw
  have := Nat.mul_le_mul_right (W d s) le
  have := mpos hd hs
  omega

/-- The slot of a label, split into location and offset. -/
theorem pos_coords (hd : 0 < d) (hs : 0 < s) (ok : Ok d s z) (u : Nat) (hu : u < n d s) :
    pos d s z u < n d s ∧
      (isSat d s u = false → pos d s z u = u) ∧
      (isSat d s u = true → 4 * m d s ≤ pos d s z u % W d s ∧ pos d s z u % W d s < 5 * m d s) := by
  have hW := W_eq (d := d) (s := s)
  cases st : isSat d s u with
  | false =>
    rw [pos_res z u st]
    exact ⟨hu, fun _ => rfl, fun h => by simp at h⟩
  | true =>
    obtain ⟨blk, i, hb, hi, rfl⟩ := sat_repr hd u hu st
    obtain ⟨aL, ks, _⟩ := blk_coords hs blk hb
    have bd := block_lt ok hs blk hb i hi
    have kb := kd_lt (d := d) ks bd
    have nL := nbr_lt d (blk / s) _ bd aL
    have lb := loc_bound hd hs _ nL
    have p := sl_pos hs z blk i hi
    have q := dm (nbr (blk / s) ((z.getD blk []).getD i 0)) (W d s)
      (4 * m d s + (blk % s * d + (z.getD blk []).getD i 0)) (by omega)
    have pe : pos d s z (sl d s blk i) =
        nbr (blk / s) ((z.getD blk []).getD i 0) * W d s +
          (4 * m d s + (blk % s * d + (z.getD blk []).getD i 0)) := by omega
    rw [pe, q.2]
    exact ⟨by omega, fun h => by simp at h, fun _ => by omega⟩

theorem pos_inj (hd : 0 < d) (hs : 0 < s) (ok : Ok d s z) (u v : Nat) (hu : u < n d s)
    (hv : v < n d s) (e : pos d s z u = pos d s z v) : u = v := by
  have hW := W_eq (d := d) (s := s)
  obtain ⟨_, ru, su⟩ := pos_coords hd hs ok u hu
  obtain ⟨_, rv, sv⟩ := pos_coords hd hs ok v hv
  have offres : ∀ w, isSat d s w = false → ¬ (4 * m d s ≤ w % W d s ∧ w % W d s < 5 * m d s) :=
    fun w h => of_decide_eq_false h
  cases stu : isSat d s u with
  | false =>
    cases stv : isSat d s v with
    | false => rw [← ru stu, ← rv stv, e]
    | true =>
      have a := sv stv
      rw [← e, ru stu] at a
      exact absurd a (offres u stu)
  | true =>
    cases stv : isSat d s v with
    | false =>
      have a := su stu
      rw [e, rv stv] at a
      exact absurd a (offres v stv)
    | true =>
      obtain ⟨blk, i, hb, hi, rfl⟩ := sat_repr hd u hu stu
      obtain ⟨blk', i', hb', hi', rfl⟩ := sat_repr hd v hv stv
      obtain ⟨_, ks, k3⟩ := blk_coords hs blk hb
      obtain ⟨_, ks', k3'⟩ := blk_coords hs blk' hb'
      have bd := block_lt ok hs blk hb i hi
      have bd' := block_lt ok hs blk' hb' i' hi'
      have kb := kd_lt (d := d) ks bd
      have kb' := kd_lt (d := d) ks' bd'
      rw [sl_pos hs z blk i hi, sl_pos hs z blk' i' hi'] at e
      obtain ⟨en, ej⟩ := dm_inj (W d s) (nbr (blk / s) ((z.getD blk []).getD i 0))
        (nbr (blk' / s) ((z.getD blk' []).getD i' 0))
        (4 * m d s + (blk % s * d + (z.getD blk []).getD i 0))
        (4 * m d s + (blk' % s * d + (z.getD blk' []).getD i' 0)) (by omega) (by omega)
        (by omega)
      obtain ⟨ek, eb⟩ := dm_inj d _ _ _ _ bd bd' (show blk % s * d + (z.getD blk []).getD i 0 =
        blk' % s * d + (z.getD blk' []).getD i' 0 by omega)
      have ea : blk / s = blk' / s := by
        have : nbr (nbr (blk / s) ((z.getD blk []).getD i 0)) ((z.getD blk []).getD i 0) =
            nbr (nbr (blk' / s) ((z.getD blk' []).getD i' 0)) ((z.getD blk []).getD i 0) := by
          rw [en]
        rw [nbr_nbr] at this
        rw [this, eb, nbr_nbr]
      have eblk : blk = blk' := by rw [← k3, ← k3', ea, ek]
      subst eblk
      rw [block_inj ok hs blk hb i i' hi hi' eb]


/-! ### The barrier, with nothing assumed about the matroid -/

/-- The intact-location property holds for every valid input. -/
theorem world_ok (hd : 0 < d) (hs : 0 < s) (ok : Ok d s z) {thr : Nat}
    (small : thr < 5 * m d s) :
    World (pub d s) (pos d s z) (W d s) thr (n d s) (E d s) (Sat d s) (Good d s z) :=
  world hd hs (fun x xb y ye yb le => order hd hs ok x xb y ye yb le)
    (fun x hx => (pos_coords hd hs ok x (List.mem_range.mp hx)).1) small

/-- **The cut barrier.**  Take the nested matroid `HomeQuota.rank` on
`n = 6 * N` labels, `N = 2 ^ d * s * d`, and the family `zs d s` of
weight orders, all with the same public optimum.  Let a deterministic
comparison algorithm with transcript `tr z` produce reports `g (tr z)`
that solve the cut task with threshold `thr < 5 * d * s` on every
input: every component larger than `thr` gets a nontrivial cut of its
weight order, recursively.  If `d ≥ 576 * 2 ^ e`, then on at least half
of the inputs the algorithm makes more than `e * N / 2 - 2`
comparisons. -/
theorem cut_barrier (hd : 0 < d) (hs : 0 < s) {thr : Nat} (small : thr < 5 * m d s)
    (tr : List (List Nat) → List Bool) (g : List Bool → List (List Nat × List Nat))
    (valid : ∀ z ∈ zs d s,
      CutTask.Valid (pub d s).r (pos d s z) thr (g (tr z)) (E d s) ∧ Det (g (tr z)))
    (e t : Nat) (he : 576 * 2 ^ e ≤ d) (ht : t + 2 ≤ e * (L d * s * d / 2)) :
    2 * ((zs d s).filter (fun z => (tr z).length ≤ t)).length ≤ (zs d s).length :=
  barrier_explicit hd hs (fun z ok => ⟨Good d s z, world_ok hd hs ok small⟩) tr g valid e t he ht


theorem sum_slow {α : Type} (l : List α) (f : α → Nat) (t : Nat) :
    (t + 1) * (l.filter (fun z => !decide (f z ≤ t))).length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : f a ≤ t
    · simp only [List.filter_cons, h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons]
      omega
    · simp only [List.filter_cons, h, decide_false, Bool.not_false, ↓reduceIte, List.length_cons,
        List.map_cons, List.sum_cons, Nat.mul_succ]
      omega

/-- The mean form: over the inputs of the family, the average number of
comparisons is more than `(e * N / 2 - 2) / 2`.  It holds for every
deterministic algorithm, hence for every distribution over them. -/
theorem cut_barrier_mean (hd : 0 < d) (hs : 0 < s) {thr : Nat} (small : thr < 5 * m d s)
    (tr : List (List Nat) → List Bool) (g : List Bool → List (List Nat × List Nat))
    (valid : ∀ z ∈ zs d s,
      CutTask.Valid (pub d s).r (pos d s z) thr (g (tr z)) (E d s) ∧ Det (g (tr z)))
    (e t : Nat) (he : 576 * 2 ^ e ≤ d) (ht : t + 2 ≤ e * (L d * s * d / 2)) :
    (t + 1) * (zs d s).length ≤ 2 * ((zs d s).map (fun z => (tr z).length)).sum := by
  have fast := cut_barrier hd hs small tr g valid e t he ht
  have split := CutCount.filter_split (zs d s) (fun z => decide ((tr z).length ≤ t))
  have slow := sum_slow (zs d s) (fun z => (tr z).length) t
  have a := Nat.mul_le_mul_left (t + 1)
    (show (zs d s).length ≤
      2 * ((zs d s).filter (fun z => !decide ((tr z).length ≤ t))).length by omega)
  have b : (t + 1) * (2 * ((zs d s).filter (fun z => !decide ((tr z).length ≤ t))).length) =
      2 * ((t + 1) * ((zs d s).filter (fun z => !decide ((tr z).length ≤ t))).length) :=
    Nat.mul_left_comm _ _ _
  omega


/-- The randomised form.  A zero-error randomised algorithm is a list of
deterministic ones, one per outcome `c` of its coins.  Summed over coins
and inputs, the comparisons exceed `(t + 1) / 2` per pair, so some input
of the family has expected cost more than `(t + 1) / 2`. -/
theorem cut_barrier_random {κ : Type} (hd : 0 < d) (hs : 0 < s) {thr : Nat}
    (small : thr < 5 * m d s) (coins : List κ)
    (tr : κ → List (List Nat) → List Bool) (g : κ → List Bool → List (List Nat × List Nat))
    (valid : ∀ c ∈ coins, ∀ z ∈ zs d s,
      CutTask.Valid (pub d s).r (pos d s z) thr (g c (tr c z)) (E d s) ∧ Det (g c (tr c z)))
    (e t : Nat) (he : 576 * 2 ^ e ≤ d) (ht : t + 2 ≤ e * (L d * s * d / 2)) :
    (t + 1) * ((zs d s).length * coins.length) ≤
      2 * (coins.map (fun c => ((zs d s).map (fun z => (tr c z).length)).sum)).sum := by
  induction coins with
  | nil => simp
  | cons c coins ih =>
    have a := cut_barrier_mean hd hs small (tr c) (g c) (valid c (by simp)) e t he ht
    have b := ih (fun c' hc' => valid c' (by simp [hc']))
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ, Nat.mul_add]
    omega

end LinearMatroid.CutOrder
