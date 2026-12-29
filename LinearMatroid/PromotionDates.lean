import LinearMatroid.CutCount

/-! Distortion lower bound for reporting intermediate masks.
Each row records one reservoir element through successive deletions.
The predictions need not be monotone. -/
namespace LinearMatroid.PromotionDates
open DecodeBound

abbrev Mask := List Bool

def misses : Mask → Mask → Nat
  | a::as, b::bs => (if a = b then 0 else 1) + misses as bs
  | [], bs => bs.length
  | as, [] => as.length

def offset (a b : Nat) := (a-b)+(b-a)

theorem distortion (a b : Mask) :
    offset (a.count true) (b.count true) ≤ misses a b := by
  unfold offset
  induction a generalizing b with
  | nil => simpa [misses] using List.count_le_length (a := true) (l := b)
  | cons x xs ih =>
    cases b with
    | nil => simpa [misses] using List.count_le_length (a := true) (l := x::xs)
    | cons y ys =>
      specialize ih ys
      cases x <;> cases y <;> simp [misses] <;> omega

/-- A monotone history with promotion after j losses has h-j wins. -/
theorem date (j h : Nat) :
    ((List.replicate j false ++ List.replicate (h-j) true).count true) = h-j := by
  simp [List.count_replicate]

def unroll : List Bool → Nat × List Bool
  | true::bs => let t := unroll bs; (t.1+1,t.2)
  | false::bs => (0,bs)
  | [] => (0,[])

theorem read (n : Nat) (bs : Mask) :
    unroll (List.replicate n true ++ false::bs) = (n,bs) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, unroll, ih]

def correction : List (Mask × Mask) → Mask
  | [] => []
  | (x,y)::xs => let a := x.count true; let b := y.count true
                 decide (b ≤ a) :: (List.replicate (offset a b) true ++ false::correction xs)

def recover : List Nat → Mask → List Nat
  | b::bs, sign::s => let t := unroll s
                      (if sign then b+t.1 else b-t.1)::recover bs t.2
  | _, _ => []

theorem decode (xs : List (Mask × Mask)) :
    recover (xs.map fun p => p.2.count true) (correction xs) =
    xs.map fun p => p.1.count true := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨x,y⟩
    simp only [List.map_cons,correction,recover,read,ih,List.cons.injEq, and_true]
    simp only [decide_eq_true_eq,offset]
    split <;> omega

theorem size (xs : List (Mask × Mask)) :
    (correction xs).length ≤ 2*xs.length + (xs.map fun p => misses p.1 p.2).sum := by
  induction xs with
  | nil => simp [correction]
  | cons p ps ih =>
    rcases p with ⟨x,y⟩
    simp only [correction, List.length_cons,List.length_append,List.length_replicate,
      List.map_cons,List.sum_cons]
    have := distortion x y
    omega

/-- The source words here are vectors of true win counts, which
identify the entire tuple of reservoir permutations. -/
theorem capacity (zs : List (List Nat)) (nd : zs.Nodup)
    (tr : List Nat → Mask) (report : Mask → List Nat) (t n d : Nat)
    (h : ∀ z ∈ zs, ∃ xs : List (Mask × Mask), xs.length = n ∧
      (xs.map fun p => misses p.1 p.2).sum ≤ d ∧
      report (tr z) = xs.map (fun p => p.2.count true) ∧
      xs.map (fun p => p.1.count true) = z) :
    (zs.filter (fun z => (tr z).length ≤ t)).length ≤ 2^(t+1) * 2^(2*n+d+1) := by
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (shortWords_length (2*n+d)))
  apply few_fast zs nd tr report _ recover
  intro z hz
  obtain ⟨xs,l,e,r,v⟩ := h z hz
  exact ⟨correction xs,shortWords_mem _ _ (by have := size xs; omega),by rw [r,decode,v]⟩

end LinearMatroid.PromotionDates
