import Std

/-! Extrema of maximal sample blocks and the charge for locating gaps. -/
namespace LinearMatroid.RunAdvice

/-- The two numbers on a sample block are the hidden advice indices of
its minimum and maximum. A whole block inside one advice class cannot
be adjacent to another whole block in that same class. -/
structure Block where
  lo : Nat
  hi : Nat
  valid : lo ≤ hi

def follows (a b : Block) := a.hi ≤ b.lo ∧ a.lo < b.hi

def hits (i : Nat) (a : Block) :=
  (if a.lo = i then 1 else 0) + (if a.hi = i then 1 else 0)

def packed : List Block → Prop
  | [] | [_] => True
  | a::b::rest => follows a b ∧ packed (b::rest)

/-- A first partial block can supply one anchor, a full block two,
and a last partial block one. Repeated singleton extrema are allowed. -/
theorem four (i : Nat) (bs : List Block) (ok : packed bs) :
    (bs.map (hits i)).sum ≤ 4 := by
  suffices ∀ a t, packed (a::t) →
      (t.map (hits i)).sum ≤
        (if i < a.hi then 0 else if a.hi < i then 4 else
          if a.lo < i then 3 else 1) by
    cases bs with
    | nil => simp
    | cons a t =>
      have := this a t ok
      have := a.valid
      simp only [List.map_cons,List.sum_cons,hits] at *
      grind
  intro a t
  induction t generalizing a with
  | nil => intro; simp
  | cons b t ih =>
    intro h
    have z := ih b h.2
    have l := h.1.1
    have r := h.1.2
    have v := b.valid
    simp only [List.map_cons,List.sum_cons,hits] at *
    grind

/-- Unit mass for each allowed slot of each live proposal. A
weighted median probe costs at most two comparisons. An unsuccessful
probe leaves at most half the previous mass. -/
theorem probe (left right here : Nat)
    (lo : left ≤ right + here) (hi : right ≤ left + here) :
    2*left ≤ left+here+right ∧ 2*right ≤ left+here+right := by omega

/-- A triple is (unsuccessful probes, starting weight, surviving weight).
Filtering additionally between searches is allowed. -/
def chain (last : Nat) : Nat → List (Nat × Nat × Nat) → Prop
  | start, [] => last ≤ start
  | start, p::ps => p.2.1 ≤ start ∧ chain last p.2.2 ps

/-- Unsuccessful probes telescope even if different sets of slots
are allowed for each location. Each search spends at most five
copies of each proposal's weight when setting up. -/
theorem telescope (ws : List (Nat × Nat × Nat))
    (localBound : ∀ p ∈ ws, 2^p.1 * p.2.2 ≤ 5*p.2.1)
    (first last : Nat) (flow : chain last first ws) :
    2^((ws.map Prod.fst).sum) * last ≤ 5^ws.length * first := by
  induction ws generalizing first with
  | nil => simpa [chain] using flow
  | cons p t ih =>
    have r := ih (fun q h => localBound q (by simp [h])) _ flow.2
    have l := flow.1
    have hp := localBound p (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.pow_add,Nat.pow_succ]
    calc
      _ = 2^p.1 * (2^((t.map Prod.fst).sum) * last) := by ac_rfl
      _ ≤ 2^p.1 * (5^t.length * p.2.2) := Nat.mul_le_mul_left _ r
      _ = 5^t.length * (2^p.1 * p.2.2) := by ac_rfl
      _ ≤ 5^t.length * (5*first) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ac_rfl

/-- An erroneous forecast can be charged to strict inversions with
the anchors plus any ties in the proposed order. -/
theorem forecast (before after tiedLeft tiedRight early late : Nat)
    (count : before + late = after + early + tiedLeft)
    (few : tiedLeft + tiedRight ≤ 4) :
    before ≤ after + early + late + 4 ∧ after ≤ before + early + late + 4 := by
  omega

/-- A label appears in only one batch of slot searches. Visits
counts the current problem before sampling, then its unique child. -/
def descends : Nat → List Nat → Prop
  | _, [] => True
  | n, m :: t => m ≤ n ∧ descends m t

def searches : Nat → List Nat → Nat
  | _, [] => 0
  | n, m :: t => n-m + searches m t

theorem once (n : Nat) (sizes : List Nat) (ok : descends n sizes) :
    searches n sizes ≤ n := by
  induction sizes generalizing n with
  | nil => simp [searches]
  | cons m t ih =>
    have := ih m ok.2
    have l := ok.1
    rw [searches]
    omega

/-- If a gap meets a long stretch of maximal true blocks, every
disjoint adjacent pair fully inside it misses a sample witness. -/
theorem miss {α : Type} (good : (α → Prop) → Prop)
    (down : ∀ A B, (∀ x, A x → B x) → good B → good A)
    (S gap witness : α → Prop)
    (ok : good (fun x => S x ∧ gap x)) (bad : ¬good witness)
    (inside : ∀ x, witness x → gap x) : ¬∀ x, witness x → S x := by
  intro h
  exact bad (down _ _ (fun x a => ⟨h x a,inside x a⟩) ok)

/-- At depth j, at most one split per boundary, each on at most
twice the average size if nontrivial. -/
theorem layer (m bins boundaries : Nat) (sizes : List Nat)
    (count : sizes.length ≤ boundaries)
    (width : ∀ s ∈ sizes, bins*s ≤ 2*m) :
    bins*sizes.sum ≤ boundaries*(2*m) := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ count)
  clear count
  induction sizes with
  | nil => simp
  | cons s t ih =>
    have a := width s (by simp)
    have b := ih (fun y hy => width y (by simp [hy]))
    rw [List.sum_cons,List.length_cons,Nat.mul_add,Nat.succ_mul]
    omega

end LinearMatroid.RunAdvice
