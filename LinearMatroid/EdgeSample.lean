import LinearMatroid.BlockSponsor

/-! Number the vertices in scan order. Only the active edges get coins.
Eligibility of an edge depends on all incoming coins except its own. -/
namespace LinearMatroid.EdgeSample
open Classical ReleaseTail BlockSponsor
noncomputable section
variable {E : Type}

structure Scan (E : Type) where
  src : E → Nat
  dst : E → Nat
  lt : ∀ i, src i < dst i
  keep : Mask E → Nat → Prop
  rule : ∀ S v, keep S v ↔ ∀ i, dst i = v → S i → ¬ keep S (src i)

variable (g : Scan E)

theorem earlier (i : E) (S : Mask E) (v : Nat) (early : v < g.dst i) :
    g.keep (add i S) v ↔ g.keep S v := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rw [g.rule, g.rule S]
    have prev (j : E) (h : g.dst j = v) :=
      ih (g.src j) (by have := g.lt j; omega) (by have := g.lt j; omega)
    constructor
    · intro a j h b k
      exact a j h (.inr b) ((prev j h).mpr k)
    · intro a j h b k
      exact a j h (b.resolve_left (by rintro rfl; omega)) ((prev j h).mp k)

def ready (i : E) (S : Mask E) : Prop :=
  g.keep S (g.src i) ∧
  ∀ j, g.dst j = g.dst i → j ≠ i → S j → ¬ g.keep S (g.src j)

theorem independent (i : E) (S : Mask E) :
    ready g i (add i S) ↔ ready g i S := by
  unfold ready
  rw [earlier g i S _ (g.lt i)]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  by_cases h : g.dst j = g.dst i
  · rw [earlier g i S _ (h ▸ g.lt j : g.src j < g.dst i)]
    simp [add,h]
    grind
  · simp [h]

theorem residual (i : E) (S : Mask E) :
    (g.keep S (g.src i) ∧ g.keep S (g.dst i)) ↔ ready g i S ∧ ¬ S i := by
  rw [g.rule S (g.dst i)]
  unfold ready
  grind

theorem victim (i : E) (S : Mask E) (a : ready g i S) (b : S i) :
    ¬ g.keep S (g.dst i) := fun k => (g.rule S _).mp k i rfl b a.1

theorem unique (i j : E) (S : Mask E) (a : ready g i S) (b : ready g j S)
    (c : S j) (h : g.dst j = g.dst i) : j = i := by
  exact Classical.byContradiction fun ne => a.2 j h ne c b.1

def pay (i : E) (S : Mask E) : Rat := if ready g i S then 1 else 0

theorem identity (p : Rat) (edges : List E) (nd : edges.Nodup) :
    let all := totalPay (pay g) edges
    let hit := totalPay (fun i => gated i (pay g i)) edges
    let empty : Mask E := fun _ => False
    p * mean p (fun S => all S - hit S) edges empty =
      (1-p) * mean p hit edges empty := by
  intro all hit empty
  have h : mean p hit edges empty = p * mean p all edges empty :=
    BlockSponsor.charge p (pay g) (by intros; simp [pay, independent]) edges nd
  have lin (xs : List E) (S : Mask E) :
      mean p (fun T => all T - hit T) xs S =
        mean p all xs S - mean p hit xs S := by
    induction xs generalizing S with
    | nil => rfl
    | cons i xs ih => simp only [mean,ih,avg]; grind
  rw [lin,h]
  grind

end
end LinearMatroid.EdgeSample
