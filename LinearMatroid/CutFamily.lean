import LinearMatroid.CutFollow
import LinearMatroid.HomeQuota
import LinearMatroid.PermCount

/-!
The explicit hard inputs of CUT_BARRIER.md for the nested matroid.

There are `2 ^ d` locations of `W = 6 * d * s` slots each, and labels
are `0, …, n - 1` with `n = 2 ^ d * W`.  Label `u` has home `u / W` and
offset `u % W`:

* offsets `[0, 4m)`: resident winners, which sit in their own slot;
* offsets `[4m, 5m)`: satellites, in `s` blocks of `d`;
* offsets `[5m, 6m)`: resident losers, which sit in their own slot.

An input `z` gives every block a list of `d` bits.  The satellite with
index `i` of block `k` of home `a` goes to the neighbour `nbr a b` of
`a` across the bit `b = z[a * s + k][i]`, to the slot with offset
`4m + k * d + b` there.  In a valid input the first `popcount a`
entries of a block are the set bits of `a` in some order and the rest
are the clear bits in some order, so who wins is public.
-/
namespace LinearMatroid.CutFamily

open CutFollow

variable (d s : Nat)

def m : Nat := d * s
def W : Nat := 6 * m d s
def L (d : Nat) : Nat := 2 ^ d
def n : Nat := L d * W d s

def home (u : Nat) : Nat := u / W d s
def off (u : Nat) : Nat := u % W d s

def isSat (u : Nat) : Bool := decide (4 * m d s ≤ off d s u ∧ off d s u < 5 * m d s)
def isRes (u : Nat) : Bool := !isSat d s u

/-- The set bits of `a`, pointing to lower neighbours. -/
def lowBits (d a : Nat) : List Nat := (List.range d).filter (fun b => decide (a / 2 ^ b % 2 = 1))

/-- The clear bits of `a`, pointing to higher neighbours. -/
def highBits (d a : Nat) : List Nat := (List.range d).filter (fun b => !decide (a / 2 ^ b % 2 = 1))

def nbr (a b : Nat) : Nat := if a / 2 ^ b % 2 = 1 then a - 2 ^ b else a + 2 ^ b

/-- The index of a satellite among those of its home. -/
def idx (u : Nat) : Nat := off d s u - 4 * m d s

/-- The bit along which the satellite `u` travels. -/
def bit (z : List (List Nat)) (u : Nat) : Nat :=
  (z.getD (home d s u * s + idx d s u / d) []).getD (idx d s u % d) 0

/-- The weight of a label: the slot it sits in. -/
def pos (z : List (List Nat)) (u : Nat) : Nat :=
  if isSat d s u then
    nbr (home d s u) (bit d s z u) * W d s + 4 * m d s + idx d s u / d * d + bit d s z u
  else u

def winner (u : Nat) : Bool :=
  decide (off d s u < 4 * m d s) ||
    (isSat d s u && decide (idx d s u % d < (lowBits d (home d s u)).length))

def E : List Nat := List.range (n d s)
def B : List Nat := (E d s).filter (winner d s)

def res (a : Nat) : List Nat :=
  (List.range (4 * m d s)).map (a * W d s + ·) ++
    (List.range (m d s)).map (a * W d s + 5 * m d s + ·)

/-- The public data: the nested matroid of `HomeQuota` and the residents. -/
def pub : Pub where
  r := HomeQuota.rank (home d s) (E d s) (B d s)
  res := res d s
  home := home d s
  isRes := isRes d s
  low := fun a => a * W d s
  high := fun a => a * W d s + (W d s - 1)

/-- `t` is a satellite with home `a`. -/
def Sat (t a : Nat) : Prop := isSat d s t = true ∧ home d s t = a

/-- The input `z` is valid. -/
def Ok (z : List (List Nat)) : Prop :=
  z.length = L d * s ∧ ∀ a < L d, ∀ k < s, ∃ pl ph,
    z.getD (a * s + k) [] = pl ++ ph ∧ pl.Perm (lowBits d a) ∧ ph.Perm (highBits d a)


/-! ### Coordinates -/

section
variable {d s : Nat}

theorem dm (a W j : Nat) (h : j < W) : (a * W + j) / W = a ∧ (a * W + j) % W = j := by
  have e : (a * W + j) / W = a := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
  have := Nat.div_add_mod (a * W + j) W
  rw [e, Nat.mul_comm] at this
  exact ⟨e, by omega⟩

theorem mpos (hd : 0 < d) (hs : 0 < s) : 0 < m d s := Nat.mul_pos hd hs

theorem W_eq : W d s = 6 * m d s := rfl

theorem kd_lt {k i : Nat} (hk : k < s) (hi : i < d) : k * d + i < m d s := by
  have := Nat.mul_le_mul_right d (show k + 1 ≤ s from hk)
  rw [Nat.succ_mul] at this
  unfold m
  rw [Nat.mul_comm d s]
  omega

theorem lab_spec (a j : Nat) (hj : j < W d s) :
    home d s (a * W d s + j) = a ∧ off d s (a * W d s + j) = j := dm a (W d s) j hj

theorem res_of (a j : Nat) (hj : j < W d s) (out : j < 4 * m d s ∨ 5 * m d s ≤ j) :
    isSat d s (a * W d s + j) = false := by
  unfold isSat
  rw [(lab_spec a j hj).2]
  exact decide_eq_false (by omega)

theorem sat_of (a j : Nat) (h1 : 4 * m d s ≤ j) (h2 : j < 5 * m d s) :
    isSat d s (a * W d s + j) = true := by
  unfold isSat
  rw [(lab_spec a j (by rw [W_eq]; omega)).2]
  exact decide_eq_true ⟨h1, h2⟩

theorem pos_res (z : List (List Nat)) (u : Nat) (h : isSat d s u = false) : pos d s z u = u := by
  simp only [pos, h, Bool.false_eq_true, ↓reduceIte]

/-! ### The geometric fields of `World` -/

theorem resBound (hd : 0 < d) (hs : 0 < s) (z : List (List Nat)) (u : Nat)
    (h : isRes d s u = true) :
    home d s u * W d s ≤ pos d s z u ∧ pos d s z u < home d s u * W d s + W d s := by
  have ns : isSat d s u = false := by simpa [isRes] using h
  have hW : 0 < W d s := by have := mpos hd hs; rw [W_eq]; omega
  have e := Nat.div_add_mod u (W d s)
  have ml := Nat.mod_lt u hW
  rw [Nat.mul_comm] at e
  rw [pos_res z u ns]
  unfold home
  omega

theorem resIs (a u : Nat) (hu : u ∈ res d s a) : isRes d s u = true ∧ home d s u = a := by
  simp only [res, List.mem_append, List.mem_map, List.mem_range] at hu
  rcases hu with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · have hj' : j < W d s := by rw [W_eq]; omega
    refine ⟨?_, (lab_spec a j hj').1⟩
    unfold isRes
    rw [res_of a j hj' (Or.inl hj)]
    rfl
  · rw [Nat.add_assoc]
    have hj' : 5 * m d s + j < W d s := by rw [W_eq]; omega
    refine ⟨?_, (lab_spec a _ hj').1⟩
    unfold isRes
    rw [res_of a _ hj' (Or.inr (by omega))]
    rfl

theorem lowIn (hd : 0 < d) (hs : 0 < s) (a : Nat) : a * W d s ∈ res d s a := by
  have := mpos hd hs
  simp only [res, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl ⟨0, by omega, rfl⟩

theorem highIn (hd : 0 < d) (hs : 0 < s) (a : Nat) : a * W d s + (W d s - 1) ∈ res d s a := by
  have := mpos hd hs
  simp only [res, List.mem_append, List.mem_map, List.mem_range]
  refine Or.inr ⟨m d s - 1, by omega, ?_⟩
  rw [W_eq]
  omega

theorem lowPos (hd : 0 < d) (hs : 0 < s) (z : List (List Nat)) (a : Nat) :
    pos d s z (a * W d s) = a * W d s := by
  have := mpos hd hs
  have h := res_of (d := d) (s := s) a 0 (by rw [W_eq]; omega) (Or.inl (by omega))
  exact pos_res z _ h

theorem highPos (hd : 0 < d) (hs : 0 < s) (z : List (List Nat)) (a : Nat) :
    pos d s z (a * W d s + (W d s - 1)) + 1 = a * W d s + W d s := by
  have := mpos hd hs
  have h := res_of (d := d) (s := s) a (W d s - 1) (by rw [W_eq]; omega)
    (Or.inr (by rw [W_eq]; omega))
  rw [pos_res z _ h]
  have : W d s = 6 * m d s := rfl
  omega

theorem resBig (a thr : Nat) (h : thr < 5 * m d s) :
    (res d s a).Nodup ∧ thr < (res d s a).length := by
  refine ⟨?_, by simp [res]; omega⟩
  refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
  · exact List.pairwise_map.mpr (List.Pairwise.imp (fun h e => h (by omega)) List.nodup_range)
  · exact List.pairwise_map.mpr (List.Pairwise.imp (fun h e => h (by omega)) List.nodup_range)
  · intro u hu v hv
    simp only [List.mem_map, List.mem_range] at hu hv
    obtain ⟨j, hj, rfl⟩ := hu
    obtain ⟨k, hk, rfl⟩ := hv
    omega

/-! ### Neighbours -/

theorem nbr_low (a b : Nat) (h : a / 2 ^ b % 2 = 1) :
    nbr a b = a - 2 ^ b ∧ 2 ^ b ≤ a ∧ nbr a b / 2 ^ b + 1 = a / 2 ^ b ∧
      nbr a b / 2 ^ (b + 1) = a / 2 ^ (b + 1) := by
  have hD : 0 < 2 ^ b := Nat.pow_pos (by omega)
  have le : 2 ^ b ≤ a := by
    by_cases c : a < 2 ^ b
    · rw [Nat.div_eq_of_lt c] at h
      omega
    · omega
  have e := Nat.add_div_right (a - 2 ^ b) hD
  have back : a - 2 ^ b + 2 ^ b = a := by omega
  rw [back] at e
  have n1 : nbr a b = a - 2 ^ b := by simp only [nbr, h, ↓reduceIte]
  refine ⟨n1, le, by rw [n1]; omega, ?_⟩
  rw [n1, Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  omega

theorem nbr_high (a b : Nat) (h : ¬ a / 2 ^ b % 2 = 1) :
    nbr a b = a + 2 ^ b ∧ a / 2 ^ b + 1 = nbr a b / 2 ^ b ∧
      nbr a b / 2 ^ (b + 1) = a / 2 ^ (b + 1) := by
  have hD : 0 < 2 ^ b := Nat.pow_pos (by omega)
  have e := Nat.add_div_right a hD
  have n1 : nbr a b = a + 2 ^ b := by simp only [nbr, h, ↓reduceIte]
  refine ⟨n1, by rw [n1]; omega, ?_⟩
  rw [n1, Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  omega

end


/-! ### Satellites and blocks -/

/-- The satellite with index `i` of block `blk`. -/
def sl (d s blk i : Nat) : Nat := blk / s * W d s + (4 * m d s + (blk % s * d + i))

section
variable {d s : Nat}

theorem sl_spec (hs : 0 < s) (blk i : Nat) (hi : i < d) :
    isSat d s (sl d s blk i) = true ∧ home d s (sl d s blk i) = blk / s ∧
      idx d s (sl d s blk i) = blk % s * d + i := by
  have kl := kd_lt (d := d) (Nat.mod_lt blk hs) hi
  have hj : 4 * m d s + (blk % s * d + i) < W d s := by rw [W_eq]; omega
  obtain ⟨e1, e2⟩ := lab_spec (d := d) (s := s) (blk / s) _ hj
  refine ⟨sat_of _ _ (by omega) (by omega), e1, ?_⟩
  unfold idx sl
  rw [e2]
  omega

theorem sl_bit (hs : 0 < s) (z : List (List Nat)) (blk i : Nat) (hi : i < d) :
    bit d s z (sl d s blk i) = (z.getD blk []).getD i 0 := by
  obtain ⟨_, e1, e2⟩ := sl_spec hs blk i hi
  obtain ⟨q1, q2⟩ := dm (blk % s) d i hi
  have := Nat.div_add_mod blk s
  unfold bit
  rw [e1, e2, q1, q2, Nat.mul_comm (blk / s) s, this]

theorem sl_pos (hs : 0 < s) (z : List (List Nat)) (blk i : Nat) (hi : i < d) :
    pos d s z (sl d s blk i) =
      nbr (blk / s) ((z.getD blk []).getD i 0) * W d s + 4 * m d s + blk % s * d +
        (z.getD blk []).getD i 0 := by
  obtain ⟨e0, e1, e2⟩ := sl_spec hs blk i hi
  obtain ⟨q1, _⟩ := dm (blk % s) d i hi
  have b := sl_bit hs z blk i hi
  simp only [pos, e0, ↓reduceIte, e1, e2, q1, b]

theorem blk_coords (hs : 0 < s) (blk : Nat) (hb : blk < L d * s) :
    blk / s < L d ∧ blk % s < s ∧ blk / s * s + blk % s = blk := by
  have := Nat.div_add_mod blk s
  rw [Nat.mul_comm] at this
  exact ⟨Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hb), Nat.mod_lt blk hs, this⟩

variable {z : List (List Nat)}

theorem block_split (ok : Ok d s z) (hs : 0 < s) (blk : Nat) (hb : blk < L d * s) :
    ∃ pl ph, z.getD blk [] = pl ++ ph ∧ pl.Perm (lowBits d (blk / s)) ∧
      ph.Perm (highBits d (blk / s)) := by
  obtain ⟨c1, c2, c3⟩ := blk_coords hs blk hb
  have := ok.2 (blk / s) c1 (blk % s) c2
  rw [c3] at this
  exact this

theorem block_perm (ok : Ok d s z) (hs : 0 < s) (blk : Nat) (hb : blk < L d * s) :
    (z.getD blk []).Perm (List.range d) := by
  obtain ⟨pl, ph, e, p1, p2⟩ := block_split ok hs blk hb
  rw [e]
  exact (p1.append p2).trans (List.filter_append_perm _ _)

theorem getD_eq {l : List Nat} {i : Nat} (h : i < l.length) : l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem getD_app_left {l l' : List Nat} {i : Nat} (h : i < l.length) :
    (l ++ l').getD i 0 = l.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_right {l l' : List Nat} {i : Nat} (h : l.length ≤ i) :
    (l ++ l').getD i 0 = l'.getD (i - l.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem getD_mem {l : List Nat} {i : Nat} (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [getD_eq h]
  exact List.getElem_mem h

theorem block_len (ok : Ok d s z) (hs : 0 < s) (blk : Nat) (hb : blk < L d * s) :
    (z.getD blk []).length = d := by
  rw [(block_perm ok hs blk hb).length_eq, List.length_range]

theorem block_lt (ok : Ok d s z) (hs : 0 < s) (blk : Nat) (hb : blk < L d * s) (i : Nat)
    (hi : i < d) : (z.getD blk []).getD i 0 < d := by
  have := getD_mem (l := z.getD blk []) (i := i) (by rw [block_len ok hs blk hb]; exact hi)
  exact List.mem_range.mp ((block_perm ok hs blk hb).mem_iff.mp this)

theorem block_inj (ok : Ok d s z) (hs : 0 < s) (blk : Nat) (hb : blk < L d * s) (i j : Nat)
    (hi : i < d) (hj : j < d) (e : (z.getD blk []).getD i 0 = (z.getD blk []).getD j 0) :
    i = j := by
  have nd : (z.getD blk []).Nodup := (block_perm ok hs blk hb).nodup_iff.mpr List.nodup_range
  have len := block_len ok hs blk hb
  rw [getD_eq (by omega), getD_eq (by omega)] at e
  have pw := List.pairwise_iff_getElem.mp nd
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd e (pw i j (by omega) (by omega) h)
  · exact h
  · exact absurd e.symm (pw j i (by omega) (by omega) h)

theorem block_surj (ok : Ok d s z) (hs : 0 < s) (blk : Nat) (hb : blk < L d * s) (b : Nat)
    (hbit : b < d) : ∃ i, i < d ∧ (z.getD blk []).getD i 0 = b := by
  have mem : b ∈ z.getD blk [] :=
    (block_perm ok hs blk hb).mem_iff.mpr (List.mem_range.mpr hbit)
  obtain ⟨i, h, e⟩ := List.getElem_of_mem mem
  have len := block_len ok hs blk hb
  exact ⟨i, by omega, by rw [getD_eq h]; exact e⟩

/-- The first `popcount` satellites of a block go down, the rest go up. -/
theorem block_side (ok : Ok d s z) (hs : 0 < s) (blk : Nat) (hb : blk < L d * s) (i : Nat)
    (hi : i < d) :
    i < (lowBits d (blk / s)).length ↔ blk / s / 2 ^ ((z.getD blk []).getD i 0) % 2 = 1 := by
  obtain ⟨pl, ph, e, p1, p2⟩ := block_split ok hs blk hb
  have len := block_len ok hs blk hb
  rw [e] at len ⊢
  rw [List.length_append] at len
  rw [← p1.length_eq]
  by_cases c : i < pl.length
  · rw [getD_app_left c]
    have := p1.mem_iff.mp (getD_mem c)
    simp only [lowBits, List.mem_filter, decide_eq_true_eq] at this
    exact iff_of_true c this.2
  · rw [getD_app_right (by omega)]
    have := p2.mem_iff.mp (getD_mem (l := ph) (i := i - pl.length) (by omega))
    simp only [highBits, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact iff_of_false c this.2

end

end LinearMatroid.CutFamily
