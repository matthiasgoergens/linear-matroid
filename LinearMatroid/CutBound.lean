import LinearMatroid.CutFamily
import LinearMatroid.CutCount

/-!
The cut barrier for the explicit family of `CutFamily`: assembling the
decoder of `CutFollow` with the counts of `CutCount` and `DecodeBound`.

The intact-location property of the nested matroid enters as the
hypothesis that `CutFollow.World` holds for every valid input.
-/
namespace LinearMatroid.CutBound

open CutFollow CutFamily CutCount CutTask

/-! ### Neighbours stay in the cube -/

theorem nbr_nbr (a b : Nat) : nbr (nbr a b) b = a := by
  by_cases h : a / 2 ^ b % 2 = 1
  · obtain ⟨n1, le, e, _⟩ := nbr_low a b h
    obtain ⟨m1, _, _⟩ := nbr_high (nbr a b) b (by omega)
    rw [m1, n1]
    omega
  · obtain ⟨n1, e, _⟩ := nbr_high a b h
    obtain ⟨m1, _, _, _⟩ := nbr_low (nbr a b) b (by omega)
    rw [m1, n1]
    omega

theorem nbr_lt (d a b : Nat) (hb : b < d) (ha : a < L d) : nbr a b < L d := by
  unfold L at *
  by_cases h : a / 2 ^ b % 2 = 1
  · obtain ⟨n1, _, _, _⟩ := nbr_low a b h
    rw [n1]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
  · obtain ⟨n1, _, _⟩ := nbr_high a b h
    have hD : 0 < 2 ^ b := Nat.pow_pos (by omega)
    have split : 2 ^ d = 2 ^ b * (2 ^ (d - b - 1) * 2) := by
      rw [← Nat.pow_succ, ← Nat.pow_add]
      congr 1
      omega
    rw [split] at ha ⊢
    have q := Nat.div_lt_of_lt_mul ha
    have up := Nat.lt_mul_div_succ a hD
    have le := Nat.mul_le_mul_left (2 ^ b) (show a / 2 ^ b + 2 ≤ 2 ^ (d - b - 1) * 2 by omega)
    rw [Nat.mul_add] at le up
    rw [n1]
    omega

/-! ### Reading the bit off a candidate location -/

def bitOf (d a c : Nat) : Nat :=
  ((List.range d).find?
    (fun i => decide (c / 2 ^ (i + 1) = a / 2 ^ (i + 1) ∧ a / 2 ^ i ≠ c / 2 ^ i))).getD 0

theorem bitOf_spec (d a b c : Nat) (hb : b < d) (h : c / 2 ^ b = nbr a b / 2 ^ b) :
    bitOf d a c = b := by
  have key : c / 2 ^ (b + 1) = a / 2 ^ (b + 1) ∧ a / 2 ^ b ≠ c / 2 ^ b := by
    have up : c / 2 ^ (b + 1) = nbr a b / 2 ^ (b + 1) := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]
    by_cases st : a / 2 ^ b % 2 = 1
    · obtain ⟨_, _, e, f⟩ := nbr_low a b st
      exact ⟨up.trans f, by omega⟩
    · obtain ⟨_, e, f⟩ := nbr_high a b st
      exact ⟨up.trans f, by omega⟩
  obtain ⟨i, hi⟩ := find_exists (List.range d)
    (fun i => decide (c / 2 ^ (i + 1) = a / 2 ^ (i + 1) ∧ a / 2 ^ i ≠ c / 2 ^ i)) b
    (List.mem_range.mpr hb) (decide_eq_true key)
  have p := List.find?_some hi
  simp only [decide_eq_true_eq] at p
  unfold bitOf
  rw [hi]
  simp only [Option.getD_some]
  exact CutDecoder.scale_unique a c i b p.1 p.2 key.1 key.2

def pick (j : Nat) (R : Nat × Nat × Nat) : Nat :=
  if j = 0 then R.1 else if j = 1 then R.2.1 else R.2.2

theorem hit_pick {D zl : Nat} {R : Nat × Nat × Nat} (h : Hit D R zl) :
    ∃ j, j < 3 ∧ pick j R / D = zl / D := by
  rcases h with h | h | h
  · exact ⟨0, by omega, h⟩
  · exact ⟨1, by omega, by simp [pick, h]⟩
  · exact ⟨2, by omega, by simp [pick, h]⟩

/-! ### One satellite of every opposite pair is decodable -/

/-- The satellite `i` of block `blk` has its destination among its
three candidates. -/
def Dec (d s : Nat) (z : List (List Nat)) (reps : List (List Nat × List Nat)) (blk i : Nat) :
    Prop :=
  ∃ j, j < 3 ∧
    pick j (cands (pub d s) reps (E d s) (blk / s) (sl d s blk i)) /
        2 ^ ((z.getD blk []).getD i 0) =
      nbr (blk / s) ((z.getD blk []).getD i 0) / 2 ^ ((z.getD blk []).getD i 0)

variable {d s thr : Nat} {z : List (List Nat)} {reps : List (List Nat × List Nat)}
  {Good : List Nat → List Nat → Nat → Nat → Prop}

theorem loc_bound (hd : 0 < d) (hs : 0 < s) (x : Nat) (hx : x < L d) :
    x * W d s + W d s ≤ n d s ∧ x * W d s < n d s := by
  have := Nat.mul_le_mul_right (W d s) (show x + 1 ≤ L d from hx)
  rw [Nat.succ_mul] at this
  have hW : 0 < W d s := by have := mpos hd hs; rw [W_eq]; omega
  unfold n
  omega

theorem pair_family (hd : 0 < d) (hs : 0 < s) (ok : Ok d s z)
    (wd : World (pub d s) (pos d s z) (W d s) thr (n d s) (E d s) (Sat d s) Good)
    (det : Det reps) (valid : Valid (pub d s).r (pos d s z) thr reps (E d s))
    (blk i : Nat) (hb : blk < L d * s) (hi : i < d) :
    Dec d s z reps blk i ∨ ∃ blk' i', blk' < L d * s ∧ i' < d ∧ Dec d s z reps blk' i' ∧
      pos d s z (sl d s blk' i') =
        blk / s * W d s + 4 * m d s + blk % s * d + (z.getD blk []).getD i 0 := by
  obtain ⟨b, hbdef⟩ : ∃ b, b = (z.getD blk []).getD i 0 := ⟨_, rfl⟩
  obtain ⟨aL, ks, _⟩ := blk_coords hs blk hb
  have bd : b < d := by rw [hbdef]; exact block_lt ok hs blk hb i hi
  have a'L : nbr (blk / s) b < L d := nbr_lt d _ b bd aL
  have hb' : nbr (blk / s) b * s + blk % s < L d * s := by
    have := Nat.mul_le_mul_right s (show nbr (blk / s) b + 1 ≤ L d from a'L)
    rw [Nat.succ_mul] at this
    omega
  obtain ⟨c1, c2⟩ := dm (nbr (blk / s) b) s (blk % s) ks
  obtain ⟨i', hi', e'⟩ := block_surj ok hs _ hb' b bd
  have p1 := sl_pos hs z blk i hi
  have p2 := sl_pos hs z (nbr (blk / s) b * s + blk % s) i' hi'
  rw [← hbdef] at p1
  rw [e', c1, c2, nbr_nbr] at p2
  have kb := kd_lt (d := d) ks bd
  obtain ⟨s1, s2, _⟩ := sl_spec (d := d) hs blk i hi
  obtain ⟨t1, t2, _⟩ := sl_spec (d := d) hs (nbr (blk / s) b * s + blk % s) i' hi'
  rw [c1] at t2
  have hW := W_eq (d := d) (s := s)
  have la := loc_bound hd hs _ aL
  have la' := loc_bound hd hs _ a'L
  have decL : ∀ (h : Hit (2 ^ b) (cands (pub d s) reps (E d s) (blk / s) (sl d s blk i))
      (nbr (blk / s) b)), Dec d s z reps blk i := fun h => by
    unfold Dec
    rw [← hbdef]
    exact hit_pick h
  have decR : ∀ (h : Hit (2 ^ b) (cands (pub d s) reps (E d s) (nbr (blk / s) b)
      (sl d s (nbr (blk / s) b * s + blk % s) i')) (blk / s)),
      Dec d s z reps (nbr (blk / s) b * s + blk % s) i' := fun h => by
    unfold Dec
    rw [e', c1, nbr_nbr]
    exact hit_pick h
  have fin : ∀ (h : Dec d s z reps (nbr (blk / s) b * s + blk % s) i'),
      ∃ blk' i', blk' < L d * s ∧ i' < d ∧ Dec d s z reps blk' i' ∧
        pos d s z (sl d s blk' i') =
          blk / s * W d s + 4 * m d s + blk % s * d + (z.getD blk []).getD i 0 := fun h =>
    ⟨_, i', hb', hi', h, by rw [← hbdef]; exact p2⟩
  by_cases hset : blk / s / 2 ^ b % 2 = 1
  · obtain ⟨_, _, sib, _⟩ := nbr_low (blk / s) b hset
    have := pair_top wd det valid (nbr (blk / s) b) (blk / s)
      (sl d s (nbr (blk / s) b * s + blk % s) i') (sl d s blk i) (2 ^ b) sib ⟨t1, t2⟩ ⟨s1, s2⟩
      (by rw [p2]; omega) (by rw [p2]; omega) (by rw [p1]; omega) (by rw [p1]; omega)
      la.1 (List.mem_range.mpr la'.2)
    rcases this with h | h
    · exact Or.inr (fin (decR h))
    · exact Or.inl (decL h)
  · obtain ⟨_, sib, _⟩ := nbr_high (blk / s) b hset
    have := pair_top wd det valid (blk / s) (nbr (blk / s) b) (sl d s blk i)
      (sl d s (nbr (blk / s) b * s + blk % s) i') (2 ^ b) sib ⟨s1, s2⟩ ⟨t1, t2⟩
      (by rw [p1]; omega) (by rw [p1]; omega) (by rw [p2]; omega) (by rw [p2]; omega)
      la'.1 (List.mem_range.mpr la.2)
    rcases this with h | h
    · exact Or.inl (decL h)
    · exact Or.inr (fin (decR h))


/-! ### Decoding an input from the reports and an advice table -/

def bitHat (d s : Nat) (reps : List (List Nat × List Nat)) (T : List Nat) (blk i : Nat) : Nat :=
  if T.getD (blk * d + i) 0 < 3 then
    bitOf d (blk / s)
      (pick (T.getD (blk * d + i) 0) (cands (pub d s) reps (E d s) (blk / s) (sl d s blk i)))
  else T.getD (blk * d + i) 0 - 3

def dec (d s : Nat) (reps : List (List Nat × List Nat)) (T : List Nat) : List (List Nat) :=
  (List.range (L d * s)).map (fun blk => (List.range d).map (fun i => bitHat d s reps T blk i))

open Classical in
/-- The advice for one satellite: a choice among its candidates if it is
decodable, its bit otherwise. -/
noncomputable def code (d s : Nat) (z : List (List Nat)) (reps : List (List Nat × List Nat))
    (blk i : Nat) : Nat :=
  if h : Dec d s z reps blk i then Classical.choose h else 3 + (z.getD blk []).getD i 0

noncomputable def table (d s : Nat) (z : List (List Nat)) (reps : List (List Nat × List Nat)) :
    List Nat :=
  (List.range (L d * s * d)).map (fun t => code d s z reps (t / d) (t % d))

theorem code_dec (blk i : Nat) (h : Dec d s z reps blk i) :
    code d s z reps blk i < 3 ∧
      pick (code d s z reps blk i) (cands (pub d s) reps (E d s) (blk / s) (sl d s blk i)) /
          2 ^ ((z.getD blk []).getD i 0) =
        nbr (blk / s) ((z.getD blk []).getD i 0) / 2 ^ ((z.getD blk []).getD i 0) := by
  have := Classical.choose_spec h
  unfold code
  simp only [h, ↓reduceDIte]
  exact this

theorem code_not (blk i : Nat) (h : ¬ Dec d s z reps blk i) :
    code d s z reps blk i = 3 + (z.getD blk []).getD i 0 := by
  unfold code
  simp only [h, ↓reduceDIte]

theorem getD_map_range {β : Type} (f : Nat → β) (K i : Nat) (h : i < K) (dflt : β) :
    ((List.range K).map f).getD i dflt = f i := by
  simp [List.getD_eq_getElem?_getD, h]

theorem idx_lt (blk i : Nat) (hb : blk < L d * s) (hi : i < d) : blk * d + i < L d * s * d := by
  have := Nat.mul_le_mul_right d (show blk + 1 ≤ L d * s from hb)
  rw [Nat.succ_mul] at this
  omega

theorem table_get (blk i : Nat) (hb : blk < L d * s) (hi : i < d) :
    (table d s z reps).getD (blk * d + i) 0 = code d s z reps blk i := by
  obtain ⟨c1, c2⟩ := dm blk d i hi
  unfold table
  rw [getD_map_range _ _ _ (idx_lt blk i hb hi), c1, c2]

theorem bitHat_ok (hs : 0 < s) (ok : Ok d s z) (blk i : Nat) (hb : blk < L d * s) (hi : i < d) :
    bitHat d s reps (table d s z reps) blk i = (z.getD blk []).getD i 0 := by
  unfold bitHat
  rw [table_get blk i hb hi]
  by_cases h : Dec d s z reps blk i
  · obtain ⟨lt, e⟩ := code_dec blk i h
    simp only [lt, ↓reduceIte]
    exact bitOf_spec d _ _ _ (block_lt ok hs blk hb i hi) e
  · rw [code_not blk i h]
    have : ¬ 3 + (z.getD blk []).getD i 0 < 3 := by omega
    simp only [this, ↓reduceIte]
    omega

theorem dec_ok (hs : 0 < s) (ok : Ok d s z) : dec d s reps (table d s z reps) = z := by
  have e1 := eq_table z []
  rw [ok.1] at e1
  refine Eq.trans ?_ e1.symm
  unfold dec
  apply List.map_congr_left
  intro blk hblk
  have hb := List.mem_range.mp hblk
  have e2 := eq_table (z.getD blk []) 0
  rw [block_len ok hs blk hb] at e2
  refine Eq.trans ?_ e2.symm
  apply List.map_congr_left
  intro i hi
  exact bitHat_ok hs ok blk i hb (List.mem_range.mp hi)

theorem dm_inj (W a a' j j' : Nat) (hj : j < W) (hj' : j' < W) (e : a * W + j = a' * W + j') :
    a = a' ∧ j = j' := by
  have h1 := dm a W j hj
  have h2 := dm a' W j' hj'
  rw [e] at h1
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

theorem table_mem (hd : 0 < d) (hs : 0 < s) (ok : Ok d s z)
    (wd : World (pub d s) (pos d s z) (W d s) thr (n d s) (E d s) (Sat d s) Good)
    (det : Det reps) (valid : Valid (pub d s).r (pos d s z) thr reps (E d s)) :
    table d s z reps ∈ advs (L d * s * d) (L d * s * d / 2) d := by
  have coords : ∀ t, t < L d * s * d → t / d < L d * s ∧ t % d < d ∧ t / d * d + t % d = t :=
    fun t ht => by
      have := Nat.div_add_mod t d
      rw [Nat.mul_comm] at this
      exact ⟨Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht), Nat.mod_lt t hd, this⟩
  refine advs_mem _ _ d hd _ (by simp [table]) ?_ ?_
  · intro v hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
    obtain ⟨c1, c2, _⟩ := coords t (List.mem_range.mp ht)
    by_cases h : Dec d s z reps (t / d) (t % d)
    · have := (code_dec _ _ h).1
      omega
    · rw [code_not _ _ h]
      have := block_lt ok hs _ c1 _ c2
      omega
  · have hW := W_eq (d := d) (s := s)
    have key := half (List.range (L d * s * d)) List.nodup_range
      (fun t => decide (code d s z reps (t / d) (t % d) < 3))
      (fun t => t / d / s * W d s + 4 * m d s + t / d % s * d + (z.getD (t / d) []).getD (t % d) 0)
      (fun t => pos d s z (sl d s (t / d) (t % d))) ?_ ?_
    · have e : (table d s z reps).filter (fun v => decide (3 ≤ v)) =
          ((List.range (L d * s * d)).filter
            (fun t => !decide (code d s z reps (t / d) (t % d) < 3))).map
            (fun t => code d s z reps (t / d) (t % d)) := by
        unfold table
        rw [List.filter_map]
        congr 1
        apply List.filter_congr
        intro t _
        show decide (3 ≤ code d s z reps (t / d) (t % d)) =
          !decide (code d s z reps (t / d) (t % d) < 3)
        by_cases c : code d s z reps (t / d) (t % d) < 3
        · rw [decide_eq_true c,
            decide_eq_false (show ¬ 3 ≤ code d s z reps (t / d) (t % d) by omega)]
          rfl
        · rw [decide_eq_false c,
            decide_eq_true (show 3 ≤ code d s z reps (t / d) (t % d) by omega)]
          rfl
      rw [e, List.length_map]
      rw [List.length_range] at key
      omega
    · intro t ht t' ht' e
      obtain ⟨c1, c2, c3⟩ := coords t (List.mem_range.mp ht)
      obtain ⟨c1', c2', c3'⟩ := coords t' (List.mem_range.mp ht')
      obtain ⟨_, k1, k3⟩ := blk_coords hs _ c1
      obtain ⟨_, k1', k3'⟩ := blk_coords hs _ c1'
      have b1 := block_lt ok hs _ c1 _ c2
      have b1' := block_lt ok hs _ c1' _ c2'
      have l1 := kd_lt (d := d) k1 b1
      have l1' := kd_lt (d := d) k1' b1'
      obtain ⟨ea, ej⟩ := dm_inj (W d s) (t / d / s) (t' / d / s)
        (4 * m d s + (t / d % s * d + (z.getD (t / d) []).getD (t % d) 0))
        (4 * m d s + (t' / d % s * d + (z.getD (t' / d) []).getD (t' % d) 0))
        (by omega) (by omega) (by omega)
      obtain ⟨ek, eb⟩ := dm_inj d (t / d % s) (t' / d % s) _ _ b1 b1' (by omega)
      have eblk : t / d = t' / d := by rw [← k3, ← k3', ea, ek]
      rw [← eblk] at eb
      have ei := block_inj ok hs _ c1 _ _ c2 c2' eb
      rw [← c3, ← c3', eblk, ei]
    · intro t ht pf
      obtain ⟨c1, c2, c3⟩ := coords t (List.mem_range.mp ht)
      have nd : ¬ Dec d s z reps (t / d) (t % d) := fun h => by
        have := (code_dec _ _ h).1
        simp [this] at pf
      rcases pair_family hd hs ok wd det valid (t / d) (t % d) c1 c2 with h | ⟨blk', i', hb', hi', dc, pe⟩
      · exact absurd h nd
      · obtain ⟨q1, q2⟩ := dm blk' d i' hi'
        refine ⟨blk' * d + i', List.mem_range.mpr (idx_lt blk' i' hb' hi'), ?_, ?_⟩
        · rw [q1, q2]
          exact decide_eq_true (code_dec _ _ dc).1
        · show pos d s z (sl d s ((blk' * d + i') / d) ((blk' * d + i') % d)) = _
          rw [q1, q2]
          exact pe


/-! ### The inputs -/

open PermCount

def blockOpts (d a : Nat) : List (List Nat) :=
  (perms (lowBits d a)).flatMap (fun p => (perms (highBits d a)).map (p ++ ·))

/-- All valid inputs. -/
def zs (d s : Nat) : List (List (List Nat)) :=
  prod ((List.range (L d * s)).map (fun blk => blockOpts d (blk / s)))

theorem zs_ok (z : List (List Nat)) (h : z ∈ zs d s) : Ok d s z := by
  obtain ⟨len, each⟩ := prod_spec _ z h
  rw [List.length_map, List.length_range] at len each
  refine ⟨len, fun a ha k hk => ?_⟩
  have lt : a * s + k < L d * s := by
    have := Nat.mul_le_mul_right s (show a + 1 ≤ L d from ha)
    rw [Nat.succ_mul] at this
    omega
  have := each (a * s + k) lt
  rw [getD_map_range _ _ _ lt, (dm a s k hk).1] at this
  simp only [blockOpts, List.mem_flatMap, List.mem_map] at this
  obtain ⟨pl, hpl, ph, hph, e⟩ := this
  exact ⟨pl, ph, e.symm, perms_perm _ _ hpl, perms_perm _ _ hph⟩

theorem blockOpts_nodup (d a : Nat) : (blockOpts d a).Nodup := by
  have nl : (lowBits d a).Nodup := List.nodup_range.filter _
  have nh : (highBits d a).Nodup := List.nodup_range.filter _
  refine flatMap_nodup _ _ (fun p _ => ?_) ?_
  · exact List.pairwise_map.mpr
      (List.Pairwise.imp (fun h e => h (List.append_cancel_left e)) (perms_nodup _ nh))
  · refine List.Pairwise.imp_of_mem ?_ (perms_nodup _ nl)
    intro p p' hp hp' ne x hx hx'
    simp only [List.mem_map] at hx hx'
    obtain ⟨q, _, rfl⟩ := hx
    obtain ⟨q', _, e⟩ := hx'
    have len : p'.length = p.length := by
      rw [(perms_perm _ _ hp).length_eq, (perms_perm _ _ hp').length_eq]
    exact ne (List.append_inj e len).1.symm

theorem blockOpts_length (d a : Nat) : fact d ≤ 2 ^ d * (blockOpts d a).length := by
  have sp := filter_split (List.range d) (fun b => decide (a / 2 ^ b % 2 = 1))
  rw [List.length_range] at sp
  have len : (blockOpts d a).length = fact (lowBits d a).length * fact (highBits d a).length := by
    unfold blockOpts
    rw [DecodeBound.flatMap_length _ (fact (highBits d a).length) _
      (fun p _ => by rw [List.length_map, perms_length]), perms_length]
  rw [len, ← Nat.mul_assoc]
  exact fact_add d _ _ sp

theorem zs_nodup : (zs d s).Nodup :=
  prod_nodup _ (fun A hA => by
    obtain ⟨blk, _, rfl⟩ := List.mem_map.mp hA
    exact blockOpts_nodup d _)

/-- There are at least `(d / 6) ^ N` inputs, for `N` satellites. -/
theorem zs_count : d ^ (L d * s * d) ≤ 6 ^ (L d * s * d) * (zs d s).length := by
  have h2 := prod_bound ((List.range (L d * s)).map (fun blk => blockOpts d (blk / s)))
    (fact d) (2 ^ d) (fun A hA => by
      obtain ⟨blk, _, rfl⟩ := List.mem_map.mp hA
      exact blockOpts_length d _)
  rw [List.length_map, List.length_range] at h2
  have h1 := Nat.pow_le_pow_left (pow_le_fact d) (L d * s)
  rw [Nat.mul_pow] at h1
  have h3 := Nat.mul_le_mul_left ((3 ^ d) ^ (L d * s)) h2
  have e6 : 6 ^ (L d * s * d) = (3 ^ d) ^ (L d * s) * (2 ^ d) ^ (L d * s) := by
    rw [Nat.mul_comm (L d * s) d, Nat.pow_mul, show (6 : Nat) = 3 * 2 from rfl, Nat.mul_pow,
      Nat.mul_pow]
  unfold zs
  rw [e6, Nat.mul_comm (L d * s) d, Nat.pow_mul, Nat.mul_assoc]
  exact Nat.le_trans h1 h3

/-! ### The barrier -/

/-- Every deterministic comparison algorithm whose reports solve the
cut task on all inputs of the family needs more than `t` comparisons on
at least half of them.  `tr z` is its transcript on the input `z` and
`g` computes its reports from the transcript. -/
theorem barrier (hd : 0 < d) (hs : 0 < s)
    (world : ∀ z, Ok d s z → ∃ Good,
      World (pub d s) (pos d s z) (W d s) thr (n d s) (E d s) (Sat d s) Good)
    (tr : List (List Nat) → List Bool) (g : List Bool → List (List Nat × List Nat))
    (valid : ∀ z ∈ zs d s,
      Valid (pub d s).r (pos d s z) thr (g (tr z)) (E d s) ∧ Det (g (tr z)))
    (t : Nat)
    (big : 6 ^ (L d * s * d) * (2 ^ (t + 2) * (4 ^ (L d * s * d) * d ^ (L d * s * d / 2))) ≤
      d ^ (L d * s * d)) :
    2 * ((zs d s).filter (fun z => (tr z).length ≤ t)).length ≤ (zs d s).length := by
  refine DecodeBound.half_slow (zs d s) zs_nodup tr g (advs (L d * s * d) (L d * s * d / 2) d) (dec d s)
    ?_ t ?_
  · intro z hz
    have ok := zs_ok z hz
    obtain ⟨Good, wd⟩ := world z ok
    obtain ⟨v, dt⟩ := valid z hz
    exact ⟨table d s z (g (tr z)), table_mem hd hs ok wd dt v, dec_ok hs ok⟩
  · rw [advs_length]
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans big zs_count) (Nat.pow_pos (by omega))

theorem advice_budget (hd : 0 < d) (s e t : Nat) (he : 576 * 2 ^ e ≤ d)
    (ht : t + 2 ≤ e * (L d * s * d / 2)) :
    6 ^ (L d * s * d) * (2 ^ (t + 2) * (4 ^ (L d * s * d) * d ^ (L d * s * d / 2))) ≤
      d ^ (L d * s * d) := by
  have N2 : L d * s * d = 2 ^ (d - 1) * s * d + 2 ^ (d - 1) * s * d := by
    have : L d = 2 ^ (d - 1) * 2 := by
      unfold L
      rw [← Nat.pow_succ]
      congr 1
      omega
    rw [this, show 2 ^ (d - 1) * 2 * s * d = 2 * (2 ^ (d - 1) * s * d) by
      simp only [Nat.mul_comm, Nat.mul_left_comm], Nat.two_mul]
  have hH : L d * s * d / 2 = 2 ^ (d - 1) * s * d := by omega
  rw [hH] at ht ⊢
  rw [N2, Nat.pow_add 6, Nat.pow_add 4, Nat.pow_add d]
  have p1 : 2 ^ (t + 2) ≤ (2 ^ e) ^ (2 ^ (d - 1) * s * d) := by
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by omega) ht
  have p2 := Nat.pow_le_pow_left he (2 ^ (d - 1) * s * d)
  rw [show (576 : Nat) = 6 * 6 * (4 * 4) from rfl, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow,
    Nat.mul_pow] at p2
  have s1 := Nat.mul_le_mul_left (6 ^ (2 ^ (d - 1) * s * d) * 6 ^ (2 ^ (d - 1) * s * d))
    (Nat.mul_le_mul_right (4 ^ (2 ^ (d - 1) * s * d) * 4 ^ (2 ^ (d - 1) * s * d) *
      d ^ (2 ^ (d - 1) * s * d)) p1)
  have s2 := Nat.mul_le_mul_right (d ^ (2 ^ (d - 1) * s * d)) p2
  refine Nat.le_trans s1 (Nat.le_trans (Nat.le_of_eq ?_) s2)
  simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

/-- The same with the arithmetic done: for `d ≥ 576 * 2 ^ e`, more than
`e * N / 2 - 2` comparisons on half of the inputs, where
`N = 2 ^ d * s * d` is the number of satellites and `n = 6 * N`. -/
theorem barrier_explicit (hd : 0 < d) (hs : 0 < s)
    (world : ∀ z, Ok d s z → ∃ Good,
      World (pub d s) (pos d s z) (W d s) thr (n d s) (E d s) (Sat d s) Good)
    (tr : List (List Nat) → List Bool) (g : List Bool → List (List Nat × List Nat))
    (valid : ∀ z ∈ zs d s,
      Valid (pub d s).r (pos d s z) thr (g (tr z)) (E d s) ∧ Det (g (tr z)))
    (e t : Nat) (he : 576 * 2 ^ e ≤ d) (ht : t + 2 ≤ e * (L d * s * d / 2)) :
    2 * ((zs d s).filter (fun z => (tr z).length ≤ t)).length ≤ (zs d s).length := by
  refine barrier hd hs world tr g valid t (advice_budget hd s e t he ht)

end LinearMatroid.CutBound
