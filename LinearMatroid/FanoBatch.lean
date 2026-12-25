import LinearMatroid.BatchGraph

/-! Finite exchange certificates on the seven nonzero binary triples. -/
namespace LinearMatroid.FanoBatch
open BatchGraph AnchorRounds

abbrev Base := List Nat
def labels := [1,2,3,4,5,6,7]
def arcs : List (Nat × Nat) := [(3,1),(3,2),(5,2),(7,4)]
def P (x y : Nat) : Prop := (x,y) ∈ arcs
def bases : List Base := labels.flatMap fun x => labels.flatMap fun y =>
  (labels.filter fun z => decide (x < y ∧ y < z ∧ x ^^^ y ^^^ z ≠ 0)).map fun z => [x,y,z]

def edge (B : Base) (x y : Nat) : Bool :=
  B.contains x && !B.contains y && decide ((B.foldl Nat.xor 0) ^^^ x ^^^ y ≠ 0)
def E (B : Base) (x y : Nat) := edge B x y = true
def allowed (B : Base) := arcs.all fun t => !edge B t.2 t.1
def candidates := bases.filter allowed
def collision (B C : Base) := arcs.any fun t => B.any fun x =>
  edge B x t.1 && edge C t.2 x
def newCount (B C : Base) := (C.filter fun x => !B.contains x).length

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem table : candidates.length = 13 ∧
    (candidates.all fun B => candidates.all fun C =>
      decide (newCount B C ≤ 2) || collision B C) = true := by decide

theorem eligible {B : Base} (h : B ∈ bases) {a : Nat → Nat}
    (u : ordered P a) (g : ordered (E B) a) : B ∈ candidates := by
  refine List.mem_filter.mpr ⟨h,List.all_eq_true.mpr ?_⟩
  intro t mem
  have l := u t.1 t.2 mem
  have ne : edge B t.2 t.1 ≠ true := fun e => Nat.lt_irrefl _ (Nat.lt_trans l (g _ _ e))
  simp [ne]

theorem upper {B C : Base} (hb : B ∈ bases) (hc : C ∈ bases) {a b : Nat → Nat}
    (h : Batch P (E B) (E C) a b) : newCount B C ≤ 2 := by
  have old : ordered P a := fun x y r => necessary h _ _ (.inl r)
  have cur : ordered P b := by
    intro x y r
    have := (h.legal (fun _ => True)).keep r
    simpa [earlier,mix] using this
  have f := List.all_eq_true.mp table.2 B (eligible hb old h.old)
  have t := List.all_eq_true.mp f C (eligible hc cur h.new)
  rcases Bool.or_eq_true_iff.mp t with l|r
  · exact of_decide_eq_true l
  obtain ⟨z,hz,k⟩ := List.any_eq_true.mp r
  obtain ⟨x,_,q⟩ := List.any_eq_true.mp k
  obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp q
  exact (blocked h (x := x) (y := z.1) (z := z.2) i hz j).elim

def witnesses : List (Base × List Nat) :=
  [([2,5,6],[5,6,3,2,1,7,4]), ([1,5,6],[5,6,3,1,2,7,4]),
   ([2,3,5],[5,3,2,1,7,4,6]), ([1,3,5],[5,3,1,2,7,4,6]),
   ([5,6,7],[7,5,6,4,3,1,2]), ([1,4,7],[7,4,3,1,5,2,6]),
   ([3,5,7],[7,5,3,1,2,4,6]), ([1,3,7],[7,3,1,4,5,2,6])]

def valid (B u : List Nat) : Bool :=
  bases.contains B && decide (u.length = 7) && labels.all (fun x => u.contains x) &&
  arcs.all (fun t => decide (u.idxOf t.1 < u.idxOf t.2)) &&
  B.all (fun x => labels.all (fun y => !edge B x y || decide (u.idxOf x < u.idxOf y)))

theorem shatter :
    (witnesses.all fun t => valid t.1 t.2) = true ∧
    (witnesses.map fun t => [1,3,7].filter (fun x => t.1.contains x)) =
      [[],[1],[3],[1,3],[7],[1,7],[3,7],[1,3,7]] := by decide

theorem lower :
    valid [1,3,5] [3,1,5,2,6,7,4] = true ∧ valid [3,6,7] [6,7,3,1,5,2,4] = true ∧
    newCount [1,3,5] [3,6,7] = 2 ∧
    (arcs.all fun t => ![6,7].contains t.2) = true := by decide

end LinearMatroid.FanoBatch
