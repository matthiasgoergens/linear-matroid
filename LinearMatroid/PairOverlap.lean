import LinearMatroid.Cover

/-! Directed constraints on independent pairs. -/
namespace LinearMatroid.PairOverlap
variable {α : Type}

/-- If the outside choice precedes the default at each active vertex,
the default positions increase along every induced arc. -/
theorem increase (arc : α → α → Prop) (x y : α → Nat)
    (known : ∀ u v, arc u v → y u < x v) (u v : α) (edge : arc u v)
    (active : x v < y v) : y u < y v :=
  Nat.lt_trans (known u v edge) active

/-- An earlier in-neighbour set spanning the default label rules
out its selection when the other item of its pair is cheaper. -/
theorem protect (M : Rank α) (pred prior : Mask α) (x : α)
    (span : M.r (add x pred) = M.r pred) (sub : Sub pred prior) :
    ¬ M.r prior < M.r (add x prior) := by
  intro h
  have := Rank.smaller sub h
  omega

/-- Discard empty pairs, then contract the default member of every
pair represented twice. The other member can be deleted for free. -/
theorem normalize (w k single paired rankAfter : Nat) (loss : k ≤ paired)
    (rank : w = rankAfter + k) :
    2*w + single ≤ 2*rankAfter + (single + 2*paired) := by omega

/-- Each of the four feasible answers intersects the support in
at least w labels. Every label occurs in exactly two answers. -/
theorem half (w u a b c d : Nat) (ha : w ≤ a) (hb : w ≤ b)
    (hc : w ≤ c) (hd : w ≤ d) (sum : a+b+c+d = 2*u) : 2*w ≤ u := by omega

/-- At most the two rank losses can be missing from the overlap. -/
theorem overlap (xs : List α) (a b c d : α → Bool)
    (ac : ∀ x, c x = true → a x = true)
    (bd : ∀ x, d x = true → b x = true) :
    (xs.filter (fun x => a x && b x)).length +
      (xs.filter c).length + (xs.filter d).length ≤
    (xs.filter (fun x => c x && d x)).length +
      (xs.filter a).length + (xs.filter b).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := ac x
    have := bd x
    simp only [List.filter_cons]
    grind

namespace Six
/-- In-neighbour masks of A0,A1,B0,B1,C0,C1. -/
def pred : Nat → Nat := fun i => [50,13,41,21,38,26][i]!
def bit (s i : Nat) := (s >>> i) % 2

/-- Delete all current sources. -/
def strip (s : Nat) : Nat :=
  ((List.range 6).map fun i =>
    if bit s i = 1 ∧ (s &&& pred i) ≠ 0 then 2^i else 0).sum

def dag (s : Nat) : Bool := strip (strip (strip (strip (strip (strip s))))) == 0

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
theorem noSplit : ∀ s : Fin 64, dag s.val = true → dag (63-s.val) = false := by
  decide +kernel

/-- Four odd-parity triples. 37 and 10 differ in five bits
and 10 is the complement of 37 with C0 removed. -/
theorem examples : [37,25,22,42,10].all dag = true := by decide +kernel

theorem fair : ∀ i : Fin 6,
    bit 37 i.val + bit 25 i.val + bit 22 i.val + bit 42 i.val = 2 := by
  decide +kernel

end Six
end LinearMatroid.PairOverlap
