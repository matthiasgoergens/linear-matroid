import LinearMatroid.Cover

/-! A parallel pair in a matroid without two independent pairs gives
one nested quota. The order of the test list is arbitrary. -/
namespace LinearMatroid.PairTower
open Classical
noncomputable section
variable {α : Type}

def up (M : Rank α) (K : Mask α) (x : α) := M.r K < M.r (add x K)

def pair (M : Rank α) (K : Mask α) (a b : α) :=
  a ≠ b ∧ up M K a ∧ up M K b ∧ ¬ up M (add a K) b

def noTwo (M : Rank α) :=
  ∀ (K : Mask α) (a b x y : α), pair M K a b → pair M K x y → ¬ up M (add x K) a

def put (K : Mask α) : List α → Mask α
  | [] => K
  | x::xs => add x (put K xs)

theorem incl (K : Mask α) (xs : List α) : Sub K (put K xs) := by
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih => exact fun y h => Or.inr (ih y h)

theorem commute (a b : α) (K : Mask α) : add a (add b K) = add b (add a K) := by
  funext y; simp [add, or_left_comm]

theorem move (K : Mask α) (xs : List α) (a : α) :
    put (add a K) xs = add a (put K xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [put, ih, commute x a, put]

theorem follow (M : Rank α) {K U : Mask α} {a b : α}
    (sub : Sub K U) (p : pair M K a b) (free : up M U a) :
    pair M U a b := by
  obtain ⟨ne,ha,hb,h⟩ := p
  have loss : ¬up M (add a U) b :=
    fun t => h (Rank.smaller (fun i e => Or.imp id (sub i) e) t)
  have e : ¬up M (add b K) a := by
    unfold up at *
    rw [commute a b]
    have := M.step a K
    omega
  have other : ¬up M (add b U) a :=
    fun t => e (Rank.smaller (fun i u => Or.imp id (sub i) u) t)
  refine ⟨ne,free,?_,loss⟩
  unfold up at *
  rw [commute a b] at other
  have := M.step b (add a U)
  omega

/-- An original nonloop x cannot become dependent on xs if the
parallel pair still raises rank after both xs and x. -/
theorem survives (M : Rank α) (ban : noTwo M) {K : Mask α} {a b x : α}
    (p : pair M K a b) (hx : up M K x) (xs : List α) (fresh : x ∉ xs)
    (free : up M (add x (put K xs)) a) : up M (put K xs) x := by
  induction xs with
  | nil => exact hx
  | cons y ys ih =>
    rw [put] at free ⊢
    have f : up M (add x (put K ys)) a :=
      Rank.smaller (fun i e => Or.imp id (fun h => Or.inr h) e) free
    have u := ih (fun h => fresh (List.mem_cons_of_mem _ h)) f
    have q := follow M (incl K ys) p (Rank.smaller (fun _ t => Or.inr t) f)
    apply Classical.byContradiction
    intro lost
    have v : up M (put K ys) y := by
      unfold up at *
      rw [commute x y] at lost
      have := M.step y (add x (put K ys))
      omega
    have loss : ¬up M (add x (put K ys)) y := by
      unfold up at *
      rw [commute x y] at lost
      have := M.step y (put K ys)
      omega
    exact ban _ a b x y q ⟨fun h => fresh (List.mem_cons.mpr (.inl h)),u,v,loss⟩ f

def count (M : Rank α) (K : Mask α) (xs : List α) := sizeOfMask (up M K) xs

theorem bound (M : Rank α) (K : Mask α) (xs : List α) :
    M.r (put K xs) ≤ M.r K + count M K xs := by
  induction xs with
  | nil => simp [put,count,sizeOfMask,tally]
  | cons x xs ih =>
    unfold count sizeOfMask at *
    rw [put,tally]
    have := M.step x (put K xs)
    split
    · omega
    · rename_i h
      have lo : ¬up M (put K xs) x := fun u => h (Rank.smaller (incl K xs) u)
      unfold up at lo
      omega

theorem independent (M : Rank α) (ban : noTwo M) {K : Mask α} {a b : α}
    (p : pair M K a b) (xs : List α) (distinct : xs.Nodup)
    (free : up M (put K xs) a) : M.r (put K xs) = M.r K + count M K xs := by
  induction xs with
  | nil => simp [put,count,sizeOfMask,tally]
  | cons x xs ih =>
    rw [put] at free ⊢
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
    have h := ih nd (Rank.smaller (fun _ e => Or.inr e) free)
    unfold count sizeOfMask at *
    rw [tally]
    have := M.step x (put K xs)
    split
    · rename_i hx
      have u := survives M ban p hx xs fresh free
      unfold up at u
      omega
    · have := bound M K (x::xs)
      simp only [put, count, sizeOfMask, tally] at this
      split at this <;> first | contradiction | omega

/-- One quota step, with ranks unnormalised. -/
theorem step (M : Rank α) (ban : noTwo M) {K : Mask α} {a b : α}
    (p : pair M K a b) (xs : List α) (distinct : xs.Nodup) :
    M.r (put K xs) = min (M.r K + count M K xs) (M.r (put (add a K) xs)) := by
  rw [move]
  have h := M.step a (put K xs)
  have := bound M K xs
  by_cases f : up M (put K xs) a
  · have := independent M ban p xs distinct f
    omega
  · unfold up at f
    omega

inductive Tower (M : Rank α) : Mask α → List (α × α) → Prop where
  | done {K} (span : ∀ x, ¬ up M K x) : Tower M K []
  | next {K a b pairs} (p : pair M K a b) (tail : Tower M (add a K) pairs) :
      Tower M K ((a,b)::pairs)

/-- The minimum of quota plus number outside, with a final root cap. -/
def envelope (M : Rank α) (xs : List α) : Mask α → List (α × α) → Nat
  | _, [] => 0
  | K, (a,_)::pairs => min (count M K xs) (1 + envelope M xs (add a K) pairs)

theorem exactRank (M : Rank α) (ban : noTwo M) {K : Mask α} {pairs}
    (t : Tower M K pairs) (xs : List α) (distinct : xs.Nodup) :
    M.r (put K xs) = M.r K + envelope M xs K pairs := by
  induction t with
  | @done K span =>
    rw [envelope]
    induction xs with
    | nil => simp [put]
    | cons x xs ih =>
      have h := ih (List.nodup_cons.mp distinct).2
      have a : ¬ up M (put K xs) x := fun u => span x (Rank.smaller (incl K xs) u)
      unfold up at a
      rw [put]
      have := M.step x (put K xs)
      omega
  | @next K a b pairs p tail ih =>
    have h := p.2.1
    unfold up at h
    have := M.step a K
    rw [step M ban p xs distinct, ih, envelope]
    omega

/-- Every greedy decision made by the nested envelope lifts through
the initial contraction, even if the cheaper list includes contracted labels. -/
theorem winner (M : Rank α) (ban : noTwo M) {K : Mask α} {pairs}
    (t : Tower M K pairs) (x : α) (xs : List α) (nd : (x::xs).Nodup)
    (wins : envelope M xs K pairs < envelope M (x::xs) K pairs) :
    up M (put (fun _ => False) xs) x := by
  have a := exactRank M ban t xs (List.nodup_cons.mp nd).2
  have b := exactRank M ban t (x::xs) nd
  rw [put] at b
  have sub : Sub (put (fun _ => False) xs) (put K xs) := by
    clear a b wins nd
    induction xs with
    | nil => exact fun _ e => False.elim e
    | cons y ys ih => exact fun i e => Or.imp id (ih i) e
  exact Rank.smaller sub (by omega)

end
end LinearMatroid.PairTower
