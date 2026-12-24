import Std

/-! A self-delimiting compression argument for critical distances.
Encode label ranks on one side of an exchange graph, and positive
distances from predictable thresholds on the other side. -/
namespace LinearMatroid.GapCode
abbrev Bits := List Bool

def bits : Nat → Nat → Bits
  | 0, _ => []
  | k+1, x => decide (x%2 = 1) :: bits k (x/2)

theorem bits_len (k x : Nat) : (bits k x).length = k := by
  induction k generalizing x <;> simp [bits, *]

theorem bits_read (k x y : Nat) (xs ys : Bits) (a : x < 2^k) (b : y < 2^k)
    (h : bits k x ++ xs = bits k y ++ ys) : x = y ∧ xs = ys := by
  induction k generalizing x y with
  | zero => simp only [Nat.pow_zero] at a b; exact ⟨by omega,h⟩
  | succ k ih =>
    simp only [bits,List.cons_append,List.cons.injEq,decide_eq_decide] at h
    rw [Nat.pow_succ] at a b
    obtain ⟨e,f⟩ := ih (x/2) (y/2) (by omega) (by omega) h.2
    exact ⟨by have := h.1; omega,f⟩

def unary : Nat → Bits
  | 0 => [false]
  | k+1 => true :: unary k

theorem unary_read (k j : Nat) (xs ys : Bits)
    (h : unary k ++ xs = unary j ++ ys) : k = j ∧ xs = ys := by
  induction k generalizing j with
  | zero => cases j <;> simp_all [unary]
  | succ k ih =>
    cases j with
    | zero => simp [unary] at h
    | succ j =>
      simp only [unary,List.cons_append,List.cons.injEq] at h
      exact ⟨congrArg Nat.succ (ih j h.2).1,(ih j h.2).2⟩

abbrev Cell := Bool × Nat
def save (L : Nat) (x : Cell) := (L - (x.2.log2 + 1))/2

def word (L : Nat) (x : Cell) :=
  x.1 :: (unary (save L x) ++ bits (L-2*save L x) x.2)

theorem fits {L : Nat} {x : Cell} (h : x.2 < 2^L) :
    x.2 < 2^(L-2*save L x) := by
  by_cases z : x.2 = 0
  · rw [z]; exact Nat.two_pow_pos _
  apply (Nat.log2_lt z).mp
  have a := (Nat.log2_lt z).mpr h
  unfold save; omega

theorem read_word {L : Nat} {x y : Cell} {xs ys : Bits}
    (a : x.2 < 2^L) (b : y.2 < 2^L)
    (h : word L x ++ xs = word L y ++ ys) : x = y ∧ xs = ys := by
  simp only [word,List.cons_append,List.cons.injEq,List.append_assoc] at h
  obtain ⟨e,r⟩ := unary_read _ _ _ _ h.2
  have c := fits b
  rw [←e] at r c
  obtain ⟨f,g⟩ := bits_read _ _ _ _ _ (fits a) c r
  exact ⟨Prod.ext h.1 f,g⟩

def encode (L : Nat) (cs : List Cell) := cs.flatMap (word L)

theorem length (L : Nat) (cs : List Cell) :
    (encode L cs).length + (cs.map (save L)).sum = cs.length * (L+2) := by
  have u (k : Nat) : (unary k).length = k+1 := by induction k <;> simp [unary, *]
  induction cs with
  | nil => simp [encode]
  | cons x cs ih =>
    simp only [encode,List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,
      List.length_cons,Nat.succ_mul,word,u,bits_len] at ih ⊢
    unfold save at *
    omega

theorem prefix_free {L : Nat} {cs ds : List Cell} {xs ys : Bits}
    (a : ∀ x ∈ cs, x.2 < 2^L) (b : ∀ x ∈ ds, x.2 < 2^L)
    (len : cs.length = ds.length) (h : encode L cs ++ xs = encode L ds ++ ys) :
    cs = ds ∧ xs = ys := by
  induction cs generalizing ds with
  | nil => cases ds <;> simp_all [encode]
  | cons x cs ih =>
    cases ds with
    | nil => simp at len
    | cons y ds =>
      simp only [List.forall_mem_cons] at a b
      simp only [encode,List.flatMap_cons,List.append_assoc] at h
      obtain ⟨e,r⟩ := read_word a.1 b.1 h
      obtain ⟨f,g⟩ := ih a.2 b.2 (by simpa using len) r
      exact ⟨by rw [e,f],g⟩

end LinearMatroid.GapCode

namespace LinearMatroid.GapCode

abbrev Values := Nat → Nat
abbrev Predict := (Nat → Bool) → Values → Nat → Nat

/-- True labels store their ranks. Others store positive offsets from
a prediction made using only the true labels' ranks. -/
def raw (keep : Nat → Bool) (r : Values) : Values := fun x => if keep x then r x else 0

def cell (p : Predict) (keep : Nat → Bool) (r : Values) (x : Nat) : Cell :=
  (keep x,if keep x then r x else r x - p keep (raw keep r) x)

def Valid (p : Predict) (keep : Nat → Bool) (r : Values) (L m : Nat) :=
  ∀ i, if i < m then r i < 2^L ∧ (keep i = false → p keep (raw keep r) i < r i)
       else keep i = false ∧ r i = 0

theorem recover {L m : Nat} {p : Predict} {a b : Nat → Bool} {r s : Values} {xs ys : Bits}
    (u : Valid p a r L m) (v : Valid p b s L m)
    (eq : encode L ((List.range m).map (cell p a r)) ++ xs =
          encode L ((List.range m).map (cell p b s)) ++ ys) :
    a = b ∧ r = s ∧ xs = ys := by
  have valid {f w} (h : Valid p f w L m) :
      ∀ x ∈ (List.range m).map (cell p f w), x.2 < 2^L := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have l := h i
    rw [ite_eq_left (List.mem_range.mp hi)] at l
    simp only [cell]; split <;> omega
  obtain ⟨cells,tails⟩ := prefix_free (valid u) (valid v) (by simp) eq
  have each := List.map_inj_left.mp cells
  have ab : a = b := by
    funext i
    by_cases h : i < m
    · exact congrArg Prod.fst (each i (List.mem_range.mpr h))
    · have x := u i; have y := v i; rw [ite_eq_right h] at x y; exact x.1.trans y.1.symm
  subst b
  have same : raw a r = raw a s := by
    funext i
    by_cases h : i < m
    · exact congrArg (fun z : Cell => if z.1 then z.2 else 0) (each i (List.mem_range.mpr h))
        |> fun g => by cases e : a i <;> simp_all only [raw,cell,ite_true,ite_false,Bool.false_eq_true]
    · have x := u i; rw [ite_eq_right h] at x; simp [raw,x.1]
  refine ⟨rfl,?_,tails⟩
  funext i
  have x := u i
  have y := v i
  by_cases h : i < m
  · rw [ite_eq_left h] at x y
    have e := congrArg Prod.snd (each i (List.mem_range.mpr h))
    simp only [cell,same] at e
    rw [same] at x
    cases z : a i
    · have := x.2 z; have := y.2 z; simp [z] at e; omega
    · simpa [z] using e
  rw [ite_eq_right h] at x y
  exact x.2.trans y.2.symm

end LinearMatroid.GapCode
