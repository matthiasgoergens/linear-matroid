import LinearMatroid.Flood
import LinearMatroid.PackingDepth

/-! Recovering the next block without a permutation of the triggers.
See PORTAL_FLOOD.md. -/
namespace LinearMatroid.PortalFlood
variable {α : Type}

theorem equalMask (xs : List α) (a b : α → Bool)
    (sub : ∀ x ∈ xs, a x → b x)
    (count : xs.countP a = xs.countP b) : ∀ x ∈ xs, a x = b x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h,s⟩ := List.forall_mem_cons.mp sub
    have le : xs.countP a ≤ xs.countP b := List.countP_mono_left s
    rw [List.countP_cons,List.countP_cons] at count
    have eq : a x = b x := by cases ha : a x <;> cases hb : b x <;> grind
    rw [eq] at count
    exact List.forall_mem_cons.mpr ⟨eq,ih s (by omega)⟩

def near (xs : List α) (adj : α → α → Bool) (mark : α → Bool) (x : α) :=
  xs.any (fun y => mark y && adj x y)

/-- The marked outsiders in the first component are a subset of
the true ones. The second test has the opposite inclusion. -/
theorem twoCounts (xs : List α) (own found actual : α → Bool) (adj : α → α → Bool)
    (sub : ∀ y ∈ xs, found y → actual y)
    (first : xs.countP found = xs.countP actual)
    (second : xs.countP (near xs adj found) =
      xs.countP (fun x => own x && near xs adj actual x)) :
    (∀ y ∈ xs, found y = actual y) ∧
    (∀ x ∈ xs, near xs adj found x → own x) := by
  have eq := equalMask xs _ _ sub first
  have same (x : α) : near xs adj actual x = near xs adj found x := by
    apply Bool.eq_iff_iff.mpr
    simp only [near,List.any_eq_true,Bool.and_eq_true]
    constructor <;> rintro ⟨y,m,h,e⟩ <;> exact ⟨y,m,by grind,e⟩
  have eq' := equalMask xs _ _ (by
    intro x hx
    rw [same x]
    exact fun h => (Bool.and_eq_true _ _).mp h |>.2) second.symm
  refine ⟨eq,fun x hx hit => ?_⟩
  exact ((Bool.and_eq_true _ _).mp ((eq' x hx).trans hit)).1

inductive Grow (e : α → α → Prop) (seed : α → Prop) : α → Prop
  | start {x} : seed x → Grow e seed x
  | left {x y} : Grow e seed y → e x y → Grow e seed x
  | right {x y} : Grow e seed x → e x y → Grow e seed y

theorem inside (block : α → Nat) (i : Nat) (e : α → α → Prop) (seed : α → Prop)
    (safe : ∀ x y, e x y → block x = block y)
    (init : ∀ x, seed x → block x = i) (x : α) (h : Grow e seed x) : block x = i := by
  induction h with
  | start s => exact init _ s
  | left _ edge ih => exact (safe _ _ edge).trans ih
  | right _ edge ih => exact (safe _ _ edge).symm.trans ih

/-- In the true next block every edge not publicly active has
both endpoints seeded by the two count tests. -/
theorem complete (all good : α → α → Prop) (seed : α → Prop)
    (free : ∀ x y, all x y → good x y ∨ (seed x ∧ seed y))
    (x : α) (h : Grow all seed x) : Grow good seed x := by
  induction h with
  | start s => exact .start s
  | left _ e ih =>
    rcases free _ _ e with g|both
    · exact .left ih g
    · exact .start both.1
  | right _ e ih =>
    rcases free _ _ e with g|both
    · exact .right ih g
    · exact .start both.2

/-- No remaining edge enters a successful candidate from another block. -/
theorem noIncoming (block : α → Nat) (i : Nat) (bad active : α → Prop)
    (edge : α → α → Prop) (early : α → Prop) (seen : α → Prop)
    (stamp : ∀ x y, edge x y → ¬bad y → early y → block x = block y)
    (count : ∀ x, seen x → block x = i)
    (touch : ∀ x y, edge x y → active y → bad y → seen x)
    (ok : ∀ y, active y → block y = i ∧ (bad y ∨ early y))
    (x y : α) (e : edge x y) (hy : active y) : block x = i := by
  obtain ⟨eq,h⟩ := ok y hy
  by_cases b : bad y
  · exact count x (touch x y e hy b)
  · exact (stamp x y e b (h.resolve_left b)).trans eq

/-- After contracting good components in an internal spanning tree,
prune all component leaves. Each remaining component uses two edges. -/
theorem sparse (b groups edges : Nat) (tree : edges + 1 = b + groups)
    (pruned : 2 * groups ≤ edges) : edges + 2 ≤ 2*b := by omega

/-- Sending the smaller part of a cut split consumes telescoping log potential. -/
theorem split (a b : Nat) :
    (1 + min a b) * (1+a+b) ≤ 2 * ((1+a)*(1+b)) := by
  rcases Nat.le_total a b with h|h
  · rw [Nat.min_eq_left h]
    have t := Nat.mul_le_mul_left (1+a) (show 1+a+b ≤ 2*(1+b) by omega)
    rw [Nat.mul_left_comm (1+a) 2] at t
    exact t
  · rw [Nat.min_eq_right h]
    have t := Nat.mul_le_mul_left (1+b) (show 1+a+b ≤ 2*(1+a) by omega)
    rw [Nat.mul_left_comm (1+b) 2, Nat.mul_comm (1+b) (1+a)] at t
    exact t

/-- If both ends were inserted or separated from the appropriate cut,
the final chain witnesses every relevant crossing. -/
theorem bridge (left right earlier later : Nat)
    (win : left ≤ earlier) (lose : later < right) (dates : earlier ≤ later) :
    left < right := by omega

/-- Pass ledger after normalising by a common cost constant.
Z includes both sorts of trigger skips and the local cuts. -/
theorem accuracy (n z j v k loss : Nat) (r : Nat → Nat)
    (init : r 0 ≤ v) (depth : 16384*v ≤ 2^k*n)
    (step : ∀ i, i < k → 65536 * r (i+1) ≤ 16*n + j + 3*r i)
    (patch : j ≤ 2*(r k + z))
    (small : 1024*z ≤ 3*n) (predict : loss ≤ r k + z) :
    96*loss ≤ n := by
  have h := Flood.lastPass r k n z j v init (by
    intro i hi
    have := step i hi
    omega) depth patch
  omega

end LinearMatroid.PortalFlood
