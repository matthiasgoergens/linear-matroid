import LinearMatroid.DateFrontier
import LinearMatroid.LoadReplay

/-! Recovering hidden equalities from endpoint lists on a preorder. -/
namespace LinearMatroid.TurnReplay
open Flood
variable {α : Type}

/-- Only the prefix tests are available to the decoder. -/
def before (test : (α → Prop) → Prop) (x y : α) :=
  ∀ A, test A → A y → A x

theorem trans (test : (α → Prop) → Prop) {x y z : α}
    (a : before test x y) (b : before test y z) : before test x z :=
  fun A ok az => a A ok (b A ok az)

theorem ordered (date : α → Nat) (test : (α → Prop) → Prop)
    (valid : ∀ i, test (fun x => date x ≤ i))
    (x y : α) (h : before test x y) : date x ≤ date y :=
  h _ (valid (date y)) (Nat.le_refl _)

/-- Equality at the endpoints also fixes every intermediate vertex. -/
theorem recover (date : α → Nat) (test : (α → Prop) → Prop)
    (valid : ∀ i, test (fun x => date x ≤ i))
    (edges : List (α × α))
    (internal : ∀ e ∈ edges, date e.1 = date e.2)
    {x y z : α} (hit : possible edges (before test) x z)
    (a : before test x y) (b : before test y z) :
    date x = date y ∧ date y = date z := by
  have := unionSafe edges _ date (ordered date test valid) internal x z hit
  have := ordered date test valid x y a
  have := ordered date test valid y z b
  omega

/-- Equal aggregate counts force every basis in the pool to fill
its quota. The list contains the individual intersection sizes. -/
theorem tight (r : Nat) (xs : List Nat)
    (bounds : ∀ x ∈ xs, x ≤ r) (total : xs.sum = xs.length * r) :
    ∀ x ∈ xs, x = r := by
  have aux : ∀ ys : List Nat, (∀ y ∈ ys, y ≤ r) → ys.sum ≤ ys.length * r := by
    intro ys
    induction ys with
    | nil => simp
    | cons y ys ih =>
      intro h
      have := h y (by simp)
      have := ih (fun z hz => h z (by simp [hz]))
      rw [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have b := bounds y (by simp)
    have c : ∀ z ∈ ys, z ≤ r := fun z hz => bounds z (by simp [hz])
    have := aux ys c
    rw [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at total
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · omega
    · exact ih c (by omega) x h

theorem strengthen (old new : (α → Prop) → Prop)
    (sub : ∀ A, new A → old A) (x y : α) (h : before old x y) :
    before new x y := fun A ok => h A (sub A ok)

/-- W includes initial entries. All quantities may be scaled by a
common denominator for rational priors. -/
theorem bill (n P D J W R T : Nat)
    (force : 2^20*P ≤ 16*n + J + W + 196614*P)
    (budget : W ≤ 4096*D)
    (weighted : 2^32*R ≤ 8*n + J + 2*D)
    (patch : J ≤ 2*(R+T)) (tiny : 2^24*T ≤ n)
    (fail : n < 2^16*(R+T)) :
    2^14*n < D ∧ 128*P < D := by omega

theorem poolBudget (n D R T : Nat)
    (large : 2^14*n < D)
    (weighted : 2^32*R ≤ 8*n + 2*(R+T) + 2*D)
    (tiny : 2^24*T ≤ n) :
    2^24*(n+6*(R+T)) ≤ 4096*D := by omega

end LinearMatroid.TurnReplay
