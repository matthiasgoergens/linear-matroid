import LinearMatroid.FlatPacking
import LinearMatroid.CapWindows

/-! Rank calculations for half-graphs and a graph obstruction from the
record condition. See HALF_GRAPH.md. -/
namespace LinearMatroid.HalfGraph
open Freeze FlatPacking

section
variable {α : Type} (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
include xs full

theorem mono {X Y : Mask α} (h : Sub X Y) : M.r X ≤ M.r Y := by
  have a := expansion M xs full X Y
  have e : join X Y = Y := by
    funext i
    exact propext ⟨fun d => d.elim (h i) id, Or.inr⟩
  rw [e] at a
  omega

/-- If every late column fails the last step over H, their joint rank
over C is at most the rank of H over C. -/
theorem late (C H Y : Mask α)
    (bad : ∀ y, Y y → M.r (add y (join C H)) = M.r (join C H)) :
    inc M C Y ≤ inc M C H := by
  have all (l : List α) :
      M.r (join (join C H) (seen Y l)) = M.r (join C H) := by
    induction l with
    | nil => rw [show join (join C H) (seen Y []) = join C H by funext x; simp [join,seen]]
    | cons y l ih =>
      by_cases m : Y y
      · have eq : join (join C H) (seen Y (y::l)) =
            add y (join (join C H) (seen Y l)) := by
          funext i
          by_cases h : i = y
          · subst i; simp [join,seen,add,m]
          · simp [join,seen,add,h]
        rw [eq]
        have := M.diminish y (join C H) (join (join C H) (seen Y l))
          (fun _ p => .inl p)
        have := M.step y (join (join C H) (seen Y l))
        have := bad y m
        omega
      · have e : seen Y (y::l) = seen Y l := by
          funext i
          by_cases h : i = y
          · subst i; simp [seen,m]
          · simp [seen,h]
        rw [e,ih]
  have a := all xs
  rw [show seen Y xs = Y by funext x; simp [seen,full]] at a
  have := mono M xs full (X := join C Y) (Y := join (join C H) Y)
    (fun _ p => Or.imp Or.inl id p)
  unfold inc
  omega

theorem escape (C H Y : Mask α) (more : inc M C H < inc M C Y) :
    ∃ y, Y y ∧ M.r (join C H) < M.r (add y (join C H)) := by
  apply Classical.byContradiction
  intro no
  apply Nat.not_lt_of_ge (late M xs full C H Y ?_) more
  intro y m
  have := M.step y (join C H)
  have neg : ¬ M.r (join C H) < M.r (add y (join C H)) := fun h => no ⟨y,m,h⟩
  omega

/-- Add the next column block. P is the prefix of old basis blocks,
Q the prefix already switched, B the next block of columns. -/
theorem advance (P Q B : Mask α) (k : Nat) (span : M.r (join Q P) = M.r Q)
    (same : M.r P = M.r Q) (diag : inc M P B = k) :
    M.r (join Q B) = M.r Q + k := by
  have a := dr M xs full (A := Q) (B := join Q B) (fun _ h => .inl h) P
  have b := dr M xs full (A := P) (B := join P B) (fun _ h => .inl h) Q
  have c := expansion M xs full P B
  have d := mono M xs full (X := join P B) (Y := join (join Q B) P)
    (fun _ h => h.elim Or.inr (fun t => .inl (.inr t)))
  have e := mono M xs full (X := join Q B) (Y := join (join P B) Q)
    (fun _ h => h.elim Or.inr (fun t => .inl (.inr t)))
  rw [show join P Q = join Q P by funext i; simp [join,or_comm]] at b
  omega

/-- After the basis switch an old element cannot exchange outside
the two adjacent column blocks Y. L consists of later old basis blocks.
The low rectangle bound is in the projection contracting A and L. -/
theorem band (A L Y : Mask α) (a : α) (rest : Mask α) (k : Nat)
    (block : M.r A = k) (pair : M.r Y = 2*k)
    (later : inc M (join A Y) L = M.r L)
    (indep : inc M A L = M.r L)
    (low : inc M (join A L) Y ≤ k)
    (mem : A a) (sub : Sub Y rest) :
    M.r (add a rest) = M.r rest := by
  have h := expansion M xs full (join A L) Y
  have g := expansion M xs full (join A Y) L
  have j := expansion M xs full A L
  rw [show join (join A L) Y = join (join A Y) L by
    funext i; simp only [join]; exact propext (by grind)] at h
  have w := mono M xs full (X := add a Y) (Y := join A Y) (by
    intro i hi
    rcases hi with rfl|p
    · exact Or.inl mem
    · exact Or.inr p)
  have := M.diminish a Y rest sub
  have := M.step a rest
  omega

end

/-- No forward shortcut on a sequence of successively earlier record
children. The child at i+1 beats every still earlier neighbour. -/
theorem noChord (E : Nat → Nat → Prop) (t s z u : Nat → Nat)
    (d : Nat)
    (time : ∀ i j, i < j → j ≤ d → t j < t i)
    (price : ∀ i j, i < j → j ≤ d → u (t j) < u (t i))
    (record : ∀ i, i < d → CapWindows.Drop (E (s i)) u (z (s i)) (t (i+1)))
    (i j : Nat) (skip : i+1 < j) (lim : j ≤ d) : ¬ E (s i) (t j) := by
  intro h
  have := (record i (by omega)).2.2 _ (time _ _ skip lim) h
  have := price _ _ skip lim
  omega

/-- Once the exchange graph is banded, every walk pays for the
difference between its endpoint levels. -/
theorem distance (level : Nat → Nat) (E : Nat → Nat → Prop)
    (edge : ∀ x y, E x y → level y ≤ level x + 1) (v : Nat → Nat)
    (n : Nat) (steps : ∀ j < n, E (v j) (v (j+1))) :
    level (v n) ≤ level (v 0) + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih (fun j m => steps j (by omega))
    have := edge _ _ (steps n (by omega))
    omega

/-- The bounded distance test is applied separately on each colour. -/
inductive Walk (E : Nat → Nat → Prop) (i : Nat) : Nat → Nat → Prop where
  | start : Walk E i i 0
  | next {j k d} : Walk E i j d → E j k → Walk E i k (d+1)

def Short (E : Nat → Nat → Prop) (D : Nat) :=
  ∀ i j n, Walk E i j n → ∃ d ≤ D, Walk E i j d

/-- Take the largest reachable lower endpoint. The empty walk
supplies the original lower endpoint. -/
noncomputable def prices (E : Nat → Nat → Prop) (L : Nat → Nat) (vertices : List Nat)
    (j : Nat) : Nat := by
  classical
  exact ((vertices.filter (fun i => decide (∃ n, Walk E i j n))).map L).foldr max 0

theorem localTest (E : Nat → Nat → Prop) (L U : Nat → Nat)
    (vertices : List Nat) (D : Nat) (short : Short E D)
    (pass : ∀ i ∈ vertices, ∀ j ∈ vertices, ∀ d ≤ D, Walk E i j d → L i ≤ U j) :
    (∀ j ∈ vertices, L j ≤ prices E L vertices j ∧ prices E L vertices j ≤ U j) ∧
    ∀ j k, E j k → prices E L vertices j ≤ prices E L vertices k := by
  classical
  have upper (j b : Nat) (h : ∀ i ∈ vertices, (∃ n, Walk E i j n) → L i ≤ b) :
      prices E L vertices j ≤ b := by
    unfold prices
    induction vertices with
    | nil => simp
    | cons i xs ih =>
      have tail := ih (by
        intro x m y n d lim
        exact pass x (by simp [m]) y (by simp [n]) d lim) (fun x m => h x (by simp [m]))
      by_cases w : ∃ n, Walk E i j n
      · have := h i (by simp) w
        simp [w]; omega
      · simpa [w]
  have lower (j i : Nat) (m : i ∈ vertices) (w : ∃ n, Walk E i j n) :
      L i ≤ prices E L vertices j := by
    unfold prices
    have go (xs : List Nat) (h : L i ∈ xs) : L i ≤ xs.foldr max 0 := by
      induction xs with
      | nil => simp at h
      | cons x xs ih =>
        rw [List.foldr_cons]
        rcases List.mem_cons.mp h with g|g
        · omega
        · have := ih g; omega
    apply go
    exact List.mem_map.mpr ⟨i,by simp [m,w],rfl⟩
  constructor
  · intro j m
    refine ⟨lower j j m ⟨0,.start⟩,upper j _ ?_⟩
    rintro i h ⟨n,w⟩
    obtain ⟨d,l,v⟩ := short _ _ _ w
    exact pass i h j m d l v
  · intro j k e
    apply upper
    rintro i m ⟨n,w⟩
    exact lower k i m ⟨n+1,.next w e⟩

end LinearMatroid.HalfGraph
