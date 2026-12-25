import Std

/-! Terminal inversion accounting for a merge schedule. Natural numbers
represent positions in a strict order, with 0 for an empty suffix. -/
namespace LinearMatroid.RunFrontier

/-- One survivor. Each triple gives the largest emission during the old
run's lifetime, the new representative and the largest emission from
the merge onward. The last run has no later emissions after its death. -/
inductive Trace : Nat → Nat → List (Nat × Nat × Nat) → Prop
| last {key t} (safe : t ≤ key) : Trace key t []
| step {key t now next later rest} (safe : now ≤ key)
    (suffix : t = max now later) (tail : Trace next later rest) :
    Trace key t ((now,next,later)::rest)

def Straddles (key : Nat) : List (Nat × Nat × Nat) → Prop
| [] => False
| (_,next,later)::rest =>
    (key < later ∧ later ≤ next) ∨ Straddles next rest

theorem charge {key t xs} (tr : Trace key t xs) (bad : key < t) :
    Straddles key xs := by
  induction tr with
  | last safe => omega
  | @step key t now next later rest safe suffix tail ih =>
    simp only [Straddles]
    by_cases h : next < later
    · exact Or.inr (ih h)
    · exact Or.inl (by omega)

/-- Only one adjacent pair of a sorted merge can straddle its threshold. -/
theorem unique {a b c d t : Nat} (ordered : b ≤ c)
    (first : a < t ∧ t ≤ b) (second : c < t ∧ t ≤ d) : False := by omega

/-- One four-way step combines four subtrees. Reserve one current
bucket per subtree. Pairing spends one old bucket and doubles capacity. -/
theorem combine (base b : Nat) (loss : Fin 4 → Nat) (extra : Nat)
    (ih : ∀ i, 2 * loss i + b ≤ base) (pair : extra ≤ b) :
    2 * (loss 0 + loss 1 + loss 2 + loss 3 + extra) + 2*b ≤ 4*base := by
  have := ih 0
  have := ih 1
  have := ih 2
  have := ih 3
  omega

/-- The two boundary edges of a contracted path need only dominate
steps taken since their own endpoints joined. -/
theorem path_step {i j k x y edge : Nat}
    (afterJoin : min i j < k)
    (left : i < k → edge ≤ x) (right : j < k → edge ≤ y) :
    edge ≤ max x y := by omega

end LinearMatroid.RunFrontier

namespace LinearMatroid.RunFrontier
/-- In the search tree, vertices are numbered by arrival. B i j bounds
the maximum representative emitted in (i,j]. The new edge p--j has
weight at most B i j. If p < i it was already competing from p onward,
so B p i ≤ B i j. -/
theorem path_bound (dist B : Nat → Nat → Nat)
    (zero : ∀ i, dist i i = 0)
    (mono : ∀ i p j, i ≤ p → p ≤ j → B i p ≤ B i j)
    (attach : ∀ j, 0 < j → ∃ p, p < j ∧ ∀ i, i < j →
      dist i j ≤ max (dist (min i p) (max i p)) (B i j) ∧
      (p < i → B p i ≤ B i j)) :
    ∀ j i, i ≤ j → dist i j ≤ B i j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro i le
    by_cases eq : i = j
    · subst i; rw [zero]; omega
    obtain ⟨p,lt,h⟩ := attach j (by omega)
    obtain ⟨step,compete⟩ := h i (by omega)
    by_cases old : p < i
    · have := ih i (by omega) p (by omega)
      specialize compete old
      simp only [Nat.min_eq_right (Nat.le_of_lt old), Nat.max_eq_left (Nat.le_of_lt old)] at step
      omega
    · have := ih p lt i (by omega)
      have := mono i p j (by omega) (by omega)
      have ip : i ≤ p := by omega
      simp only [Nat.min_eq_left ip, Nat.max_eq_right ip] at step
      omega
end LinearMatroid.RunFrontier

namespace LinearMatroid.RunFrontier
variable {V : Type}

/-- A walk using only edges cheaper than the candidate. -/
inductive Light (edge : V → V → Prop) : V → V → Prop
| nil (x) : Light edge x x
| cons {x y z} : edge x y → Light edge y z → Light edge x z

theorem sameSide {edge : V → V → Prop} (cut : V → Bool)
    (cheap : ∀ x y, edge x y → cut x = cut y)
    {x y} (h : Light edge x y) : cut x = cut y := by
  induction h with
  | nil => rfl
  | cons e _ ih => exact (cheap _ _ e).trans ih

/-- Contract one piece. For the retained edges no heavier than the
candidate, orient boundary edges outwards. The path condition connects
any two such inside endpoints by cheaper edges. Recolour the whole
piece without changing any endpoint colour of any noninternal edge
in this prefix. Thus the candidate's winning cut descends. -/
theorem descend (piece cut : V → Bool) (edge early : V → V → Prop)
    (cheap : ∀ x y, edge x y → cut x = cut y)
    (orient : ∀ x y, early x y → piece y = false)
    (paths : ∀ x y u v, early x y → early u v →
      piece x = true → piece u = true → Light edge x u) :
    ∃ c : V → Bool, (∀ x y, piece x = true → piece y = true → c x = c y) ∧
      ∀ x y, early x y → c x = cut x ∧ c y = cut y := by
  have common : ∃ b : Bool, ∀ x y, early x y → piece x = true → b = cut x := by
    by_cases h : ∃ x y, early x y ∧ piece x = true
    · obtain ⟨x,y,p,i⟩ := h
      exact ⟨cut x, fun u v q j => sameSide cut cheap (paths x y u v p q i j)⟩
    · exact ⟨false, fun x y p i => False.elim (h ⟨x,y,p,i⟩)⟩
  obtain ⟨b,h⟩ := common
  refine ⟨fun x => if piece x then b else cut x, ?_, ?_⟩
  · intro x y i j
    simp [i,j]
  · intro x y p
    cases hx : piece x with
    | false => simp [hx,orient x y p]
    | true => simp [hx,orient x y p,h x y p hx]

/-- Only the entire candidate graph must span. No connectivity
assumption about the residual forest is needed. -/
theorem shrink (m n kept flags n' m' : Nat)
    (connected : n ≤ m+1) (forest : kept+1 ≤ n)
    (few : 16*flags ≤ m) (rounds : 4*n' ≤ n)
    (contract : m'+n ≤ kept+flags+n') :
    16*m' ≤ 5*m := by omega
end LinearMatroid.RunFrontier
