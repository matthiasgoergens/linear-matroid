import LinearMatroid.GapCode

/-! Reuse earlier upper endpoints on arbitrary dense direction graphs. -/
namespace LinearMatroid.RecordCaps
open GapCode

abbrev Link := Nat → Nat → Prop
variable (E : Link) [DecidableRel E] (z u : Nat → Nat)

/-- The source's own upper offer, tightened by all earlier adjacent reports. -/
def cap (seen : List Nat) (s : Nat) : Nat :=
  ((seen.filter (fun t => decide (E s t))).map u).foldr min (z s)

theorem step (t : Nat) (seen : List Nat) (s : Nat) :
    cap E z u (t::seen) s = if E s t then min (u t) (cap E z u seen s)
      else cap E z u seen s := by
  by_cases h : E s t <;> simp [cap,h]

theorem ceiling (seen : List Nat) (s : Nat) :
    cap E z u seen s ≤ z s ∧ ∀ t ∈ seen, E s t → cap E z u seen s ≤ u t := by
  induction seen with
  | nil => simp [cap]
  | cons t xs ih =>
    rw [step]
    constructor
    · split <;> omega
    intro j m h
    rcases List.mem_cons.mp m with rfl|m
    · simp [h]; omega
    · have := ih.2 j m h
      split <;> omega

theorem origin (seen : List Nat) (s : Nat) (lt : cap E z u seen s < z s) :
    ∃ t ∈ seen, E s t ∧ u t = cap E z u seen s := by
  induction seen with
  | nil => simp [cap] at lt
  | cons t xs ih =>
    rw [step] at lt ⊢
    by_cases h : E s t
    · simp [h] at lt ⊢
      by_cases k : u t ≤ cap E z u xs s
      · exact .inl (by omega)
      rw [Nat.min_eq_right (by omega : cap E z u xs s ≤ u t)]
      obtain ⟨i,m,g,r⟩ := ih (by omega)
      exact .inr ⟨i,m,g,r⟩
    · simp [h] at lt ⊢
      obtain ⟨i,m,g,r⟩ := ih lt
      exact ⟨i,by simp [m],g,r⟩

/-- A source of hidden rank p witnessing the query still works after tightening. -/
theorem witness (seen : List Nat) (s p l h : Nat)
    (a : l ≤ p) (b : p ≤ z s) (c : z s ≤ h)
    (f : ∀ t ∈ seen, E s t → p ≤ u t) :
    l ≤ cap E z u seen s ∧ cap E z u seen s ≤ h := by
  have := (ceiling E z u seen s).1
  by_cases g : cap E z u seen s < z s
  · obtain ⟨i,m,v,r⟩ := origin E z u seen s g
    have := f i m v
    omega
  omega

/-- An old price in the descending scan comes from an adjacent earlier target. -/
def Old (seen : List Nat) (t v : Nat) :=
  ∃ s, E s t ∧ cap E z u seen s = v ∧ v < z s

omit [DecidableRel E] in
def Triangle (t : Nat) (rows : List (Nat × Nat)) :=
  (∀ a ∈ rows, E a.1 t ∧ E a.1 a.2) ∧
  rows.Pairwise (fun a b => ¬ E a.1 b.2)

/-- Large descending sets of distinct old prices force a triangle at the target. -/
theorem triangle (seen : List Nat) (t : Nat) (values : List Nat)
    (ord : values.Pairwise (· > ·)) (h : ∀ v ∈ values, Old E z u seen t v) :
    ∃ rows, Triangle E t rows ∧ rows.map (fun a => u a.2) = values ∧
      ∀ a ∈ rows, a.2 ∈ seen := by
  induction values with
  | nil => exact ⟨[],by simp [Triangle],rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨larger,tail⟩ := List.pairwise_cons.mp ord
    obtain ⟨s,hub,eq,lt⟩ := h x (by simp)
    obtain ⟨i,m,edge,key⟩ := origin E z u seen s (by omega)
    obtain ⟨rows,⟨good,tri⟩,map,prev⟩ := ih tail (fun y k => h y (by simp [k]))
    refine ⟨(s,i)::rows,⟨?_,List.pairwise_cons.mpr ⟨?_,tri⟩⟩,by simp [map,key,eq],?_⟩
    · simp only [List.forall_mem_cons]; exact ⟨⟨hub,edge⟩,good⟩
    · intro a k link
      have hv : u a.2 ∈ xs := map ▸ List.mem_map.mpr ⟨a,k,rfl⟩
      have := larger _ hv
      have := (ceiling E z u seen s).2 _ (prev a k) link
      omega
    · simp only [List.forall_mem_cons]; exact ⟨m,prev⟩

/-- Sources rejected at their original offer can never be fresh again. -/
def FreshLoss (seen : List Nat) (t s : Nat) :=
  E s t ∧ cap E z u seen s = z s ∧ u t < z s

theorem spent {seen : List Nat} {t s : Nat} (h : FreshLoss E z u seen t s)
    (later : List Nat) (m : t ∈ later) : cap E z u later s < z s :=
  Nat.lt_of_le_of_lt ((ceiling E z u later s).2 t m h.1) h.2.2

/-- Each reused offer that is too high selects a previous target i. -/
def Drop (seen : List Nat) (t s i : Nat) :=
  E s t ∧ i ∈ seen ∧ E s i ∧ u i = cap E z u seen s ∧ u t < u i

/-- The same source and previous target cannot be charged again. -/
theorem once {seen : List Nat} {t s i : Nat} (h : Drop E z u seen t s i)
    {later : List Nat} (m : t ∈ later) (v : Nat) : ¬ Drop E z u later v s i := by
  intro g
  have := (ceiling E z u later s).2 _ m h.1
  have := h.2.2.2.2
  have := g.2.2.2.1
  omega

/-- The chosen source has no other earlier neighbour with a smaller ceiling. -/
theorem gap {seen : List Nat} {t s i : Nat} (h : Drop E z u seen t s i)
    {j : Nat} (m : j ∈ seen) (small : u j < u i) : ¬ E s j := by
  intro e
  have := (ceiling E z u seen s).2 _ m e
  have := h.2.2.2.1
  omega

omit [DecidableRel E] in
theorem rectangle {t : Nat} {rows : List (Nat × Nat)} (h : Triangle E t rows)
    {a b : List (Nat × Nat)} (eq : rows = a ++ b) :
    ∀ x ∈ a, ∀ y ∈ b, ¬ E x.1 y.2 := by
  have tri := h.2
  rw [eq] at tri
  exact (List.pairwise_append.mp tri).2.2

/-- The first nonrejected entry of a descending menu hits the bracket. -/
theorem scan (l h : Nat) (xs : List Nat) (ord : xs.Pairwise (· > ·))
    (hit : ∃ z ∈ xs, l ≤ z ∧ z ≤ h) :
    ∃ bad y rest, xs = bad ++ y::rest ∧ (∀ v ∈ bad, h < v) ∧ l ≤ y ∧ y ≤ h := by
  induction xs with
  | nil => simp at hit
  | cons x xs ih =>
    obtain ⟨gt,tail⟩ := List.pairwise_cons.mp ord
    obtain ⟨v,m,a,b⟩ := hit
    by_cases high : h < x
    · have mx := (List.mem_cons.mp m).resolve_left (by omega)
      obtain ⟨bad,y,rest,eq,f,r⟩ := ih tail ⟨v,mx,a,b⟩
      exact ⟨x::bad,y,rest,by simp [eq],List.forall_mem_cons.mpr ⟨high,f⟩,r⟩
    have := (List.mem_cons.mp m).elim (fun e => Nat.le_of_eq e) (fun k => Nat.le_of_lt (gt v k))
    exact ⟨[],x,xs,rfl,by simp,by omega,by omega⟩

def indexCode (k : Nat) : Bits := unary k.log2 ++ bits (k.log2+1) k

theorem decode (i j : Nat) (a b : Bits) (eq : indexCode i ++ a = indexCode j ++ b) :
    i = j ∧ a = b := by
  simp only [indexCode,List.append_assoc] at eq
  obtain ⟨h,r⟩ := unary_read _ _ _ _ eq
  have le := Nat.lt_log2_self (n:=i)
  rw [h] at r le
  exact bits_read _ _ _ _ _ le Nat.lt_log2_self r

theorem cost (k : Nat) : (indexCode k).length = 2*k.log2 + 2 := by
  have len (n : Nat) : (unary n).length = n+1 := by induction n <;> simp [unary, *]
  simp only [indexCode,List.length_append,len,bits_len]
  omega

end LinearMatroid.RecordCaps
