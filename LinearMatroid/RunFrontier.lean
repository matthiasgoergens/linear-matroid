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

namespace LinearMatroid.RunFrontier

/-- A pair in increasing order. Keys and counts are ghost data.
A singleton uses equal keys and zero lower count. -/
structure Entry where
  lo : Nat
  hi : Nat
  lowCount : Nat
  highCount : Nat
  safe : Bool

/-- The reverse pass reads only the inherited bit and the scan state.
Return (low bit, high bit, next state). -/
def propagate (seen safe : Bool) : Bool × Bool × Bool :=
  (seen && safe, safe, seen || safe)

def uncovered (xs : List Entry) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => (if x.safe then 0 else x.lowCount + x.highCount) + uncovered rest

def afterScan (seen : Bool) (xs : List Entry) : Nat :=
  match xs with
  | [] => 0
  | x :: rest =>
    let (l,h,s) := propagate seen x.safe
    (if l then 0 else x.lowCount) + (if h then 0 else x.highCount) + afterScan s rest

theorem scan_budget (b : Nat) (xs : List Entry)
    (cap : ∀ x ∈ xs, x.lowCount ≤ b) (seen : Bool) :
    afterScan seen xs ≤ uncovered xs + (if seen then 0 else b) := by
  induction xs generalizing seen with
  | nil => simp [afterScan, uncovered]
  | cons x xs ih =>
    have bound := cap x (by simp)
    have tail := ih (fun y hy => cap y (by simp [hy])) (seen || x.safe)
    cases seen <;> cases hs : x.safe <;>
      simp [afterScan, uncovered, propagate, hs] at tail ⊢ <;> omega

/-- The threshold is the largest emission from this merge onwards.
The sorted list invariant supplies a lower bound for the next pair. -/
inductive Valid (t : Nat) : Nat → List Entry → Prop
| nil (k) : Valid t k []
| cons {k x xs} (order : k ≤ x.lo) (pair : x.lo ≤ x.hi)
    (cert : x.safe = true → t ≤ x.hi) (tail : Valid t x.hi xs) :
    Valid t k (x :: xs)

def Sound (t : Nat) (seen : Bool) : List Entry → Prop
  | [] => True
  | x :: rest =>
    let (l,h,s) := propagate seen x.safe
    (l = true → t ≤ x.lo) ∧ (h = true → t ≤ x.hi) ∧ Sound t s rest

theorem scan_sound {t k xs} (v : Valid t k xs) (seen : Bool)
    (prior : seen = true → t ≤ k) : Sound t seen xs := by
  induction v generalizing seen with
  | nil => trivial
  | cons order pair cert _ ih =>
    simp only [Sound, propagate, Bool.and_eq_true]
    refine ⟨fun h => Nat.le_trans (prior h.1) order, cert, ih _ ?_⟩
    simp only [Bool.or_eq_true]
    exact fun h => h.elim (fun p => Nat.le_trans (Nat.le_trans (prior p) order) pair) cert

/-- Extend a propagated certificate back to the child's creation.
Every surviving child competed throughout its own lifetime. -/
theorem extend_safe {during later key : Nat} (competes : during ≤ key)
    (passed : later ≤ key) : max during later ≤ key := by omega

end LinearMatroid.RunFrontier

namespace LinearMatroid.RunFrontier

/-- Ledger for completed batches. Parameters are exposure count, packet
count cap, packet size cap, charged survivors and scan work. A batch
owns its creation and the cache repairs when its packets empty. -/
inductive Ledger : Nat → Nat → Nat → Nat → Nat → Prop
| start {work} (cost : work ≤ 100 * 64^2) : Ledger 64 64 1 0 work
| carry {n p b} {loss work : Fin 8 → Nat} {extra scans}
    (children : ∀ i, Ledger n p b (loss i) (work i))
    (cross : extra ≤ 3*b) (cost : scans ≤ 100 * (2*p)^2) :
    Ledger (8*n) (2*p) (4*b)
      (loss 0 + loss 1 + loss 2 + loss 3 + loss 4 + loss 5 + loss 6 + loss 7 + extra)
      (work 0 + work 1 + work 2 + work 3 + work 4 + work 5 + work 6 + work 7 + scans)

theorem ledger_bound {n p b loss work} (h : Ledger n p b loss work) :
    256*loss + 192*b ≤ 3*n ∧ work + 100*p^2 ≤ 12800*n := by
  induction h with
  | start cost => omega
  | @carry n p b l w extra scans children cross cost ih =>
    have h0 := ih 0
    have h1 := ih 1
    have h2 := ih 2
    have h3 := ih 3
    have h4 := ih 4
    have h5 := ih 5
    have h6 := ih 6
    have h7 := ih 7
    rw [Nat.mul_pow] at cost ⊢
    omega

end LinearMatroid.RunFrontier

namespace LinearMatroid.RunFrontier

/-- Reachability from final packet maxima along recorded comparisons. -/
inductive Marked {α : Type} (final : α → Prop) (arc : α → α → Prop) : α → Prop
| root {x} : final x → Marked final arc x
| step {x y} : Marked final arc x → arc x y → Marked final arc y

/-- The two endpoints were maxima at link time. The target competed
from exposure until then. The source's suffix covers the rest. -/
theorem marked_safe {α : Type} {final : α → Prop} {arc : α → α → Prop}
    (key suffix : α → Nat)
    (root : ∀ x, final x → suffix x ≤ key x)
    (link : ∀ x y, arc x y → key x ≤ key y ∧
      ∃ before after, suffix y = max before after ∧ before ≤ key y ∧ after ≤ suffix x)
    {x} (h : Marked final arc x) : suffix x ≤ key x := by
  induction h with
  | root h => exact root _ h
  | @step x y _ e ih =>
    obtain ⟨_, _, _, _, _, _⟩ := link x y e
    omega

/-- A row is a sequence of quartets in increasing order. A quartet
with marked maximum can contain unmarked children only before the first
marked maximum has been seen. Each such child costs at most b. -/
structure Quartet where
  top : Bool
  loss : Nat

inductive Chain (b : Nat) : Bool → List Quartet → Prop
| nil (seen) : Chain b seen []
| cons {seen q qs} (cap : q.loss ≤ 3*b)
    (closed : seen = true → q.loss = 0)
    (tail : Chain b (seen || q.top) qs) : Chain b seen (q :: qs)

def newLoss : List Quartet → Nat
| [] => 0
| q :: qs => (if q.top then q.loss else 0) + newLoss qs

theorem chain_budget {b seen qs} (h : Chain b seen qs) :
    newLoss qs ≤ if seen then 0 else 3*b := by
  induction h with
  | nil => simp [newLoss]
  | @cons seen q qs cap closed _ ih =>
    cases seen <;> cases ht : q.top <;> simp [newLoss,ht] at closed ih ⊢ <;> omega

end LinearMatroid.RunFrontier
