import LinearMatroid.SealForest
import LinearMatroid.WitnessClock

namespace LinearMatroid.CrossingReport
open SealForest
variable {α : Type}

/-- Test edges individually for membership in some admissible
realisation. They need not all occur in one realisation. -/
def possible (edge : α → α → Prop) (E : List (α × α)) (e : α × α) : Prop :=
  ∃ F : List (α × α), e ∈ F ∧ (∀ f ∈ F, edge f.1 f.2) ∧
    (F.map Prod.fst).Perm (E.map Prod.fst) ∧
    (F.map Prod.snd).Perm (E.map Prod.snd)

theorem unionSafe (block : α → Nat) (edge : α → α → Prop)
    (ordered : ∀ a b, edge a b → block a ≤ block b)
    {E U : List (α × α)} (internal : ∀ e ∈ E, block e.1 = block e.2)
    (legal : ∀ e ∈ U, possible edge E e)
    {x y : α} (path : Reach U x y) : block x = block y := by
  apply reach_internal block _ path
  intro e he
  obtain ⟨F,mem,ok,l,r⟩ := legal e he
  exact Seal.noCross block E F internal (fun f h => ordered _ _ (ok f h)) l r e mem

theorem unionComplete (edge : α → α → Prop) {E U : List (α × α)}
    (ok : ∀ e ∈ E, edge e.1 e.2)
    (all : ∀ e, possible edge E e → e ∈ U)
    {x y : α} (path : Reach E x y) : Reach U x y :=
  path.mono (fun e h => all e ⟨E,h,ok,List.Perm.refl _,List.Perm.refl _⟩)

/-- The colouring is a proof device. The decoder only needs the
target and report masks. -/
theorem predict (block slot : α → Nat) (date : Nat → Nat) (colour : Nat → Bool)
    (x y z : α) (u : Nat)
    (same : block x = block y)
    (red : colour (block y) = true) (blue : colour (block z) = false)
    (cross : block x ≠ block z → date (block x) ≤ slot z)
    (report : slot z < u) (target : slot y < date (block y)) :
    slot y < u - 1 := by
  have neq : block x ≠ block z := by grind
  have := cross neq
  rw [same] at this
  omega

/-- D residuals, C with paths of length at most 2^18, P retained
after colouring and E internal edges. Counts in common units. -/
theorem obstruction (n D C P E J R T : Nat)
    (force : 2^20*P ≤ 8*n + J + 3*P + 2*E)
    (cut : C ≤ 4*P) (paths : E ≤ 2^18*P)
    (weighted : 2^32*R ≤ 8*n + J + 2*D)
    (patch : J ≤ 2*(R+T)) (tiny : 2^24*T ≤ n)
    (fail : n < 2^16*(R+T)) :
    2^14*n < D ∧ 2^20*C < D := by omega

end LinearMatroid.CrossingReport

namespace LinearMatroid.CrossingReport

/-- No order between the two slots is required. The public report
cannot have been usable at any earlier (negative) batch. -/
theorem noEarly (last split slot upper proposed : Nat)
    (left : last ≤ split) (right : split ≤ slot)
    (report : slot < upper) (failed : proposed ≤ last) :
    ¬ upper ≤ proposed := by omega

theorem forced (last split slot upper proposed own target : Nat)
    (left : last ≤ split) (right : split ≤ slot)
    (report : slot < upper) (ready : upper ≤ proposed)
    (history : proposed ≤ last ∨ own < proposed)
    (early : target < own) : target < proposed - 1 := by omega

end LinearMatroid.CrossingReport

namespace LinearMatroid.CrossingReport

/-- With arbitrary split points in each block, the direct, crossing
and split witnesses can also be counted in separate experiments on
the same public history. -/
theorem unionCount (D direct external internal total : Nat)
    (a : 2^20*direct < D) (b : 2^20*external < D)
    (c : 2^20*internal < D) (sub : total ≤ direct + external + internal) :
    2^18*total < D := by omega

end LinearMatroid.CrossingReport
