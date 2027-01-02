import LinearMatroid.CutDecay
import LinearMatroid.LocalCut
import LinearMatroid.ScaleRepair

/-! Preserve each future cut through two ordered pairs of sample calls. -/
namespace LinearMatroid.DiagonalRepair
open Freeze MaskLayers
variable {α : Type}

def neg (A : Mask α) : Mask α := fun x => ¬ A x
def diff (A B : Mask α) : Mask α := fun x => A x ∧ ¬ B x
def toggle (A B : Mask α) := join (diff A B) (diff B A)

def cost (r : Mask α → Nat) (A : Mask α) :=
  r A + r (neg A) - r (fun _ => True)

theorem coverRank (r : Mask α → Nat) (sm : Submod r) (A : Mask α) :
    r (fun _ => True) ≤ r A + r (neg A) := by
  have h := sm A (neg A)
  rw [show join A (neg A) = (fun _ => True) by funext x; simp [join,neg]; exact Classical.em _] at h
  omega

theorem symmetric (r : Mask α → Nat) (A : Mask α) :
    cost r (neg A) = cost r A := by
  unfold cost
  rw [show neg (neg A) = A by funext x; simp [neg], Nat.add_comm]

theorem costSub (r : Mask α → Nat) (sm : Submod r) : Submod (cost r) := by
  intro A B
  have h := sm A B
  have g := sm (neg A) (neg B)
  rw [show join (neg A) (neg B) = neg (meet A B) by
        funext x; simp only [join,meet,neg]; grind,
      show meet (neg A) (neg B) = neg (join A B) by
        funext x; simp [meet,join,neg]] at g
  have := coverRank r sm (join A B)
  have := coverRank r sm (meet A B)
  unfold cost
  omega

theorem triangle (r : Mask α → Nat) (sm : Submod r) (A B : Mask α) :
    cost r (toggle A B) ≤ cost r A + cost r B := by
  have h := costSub r sm A (neg B)
  rw [symmetric r B, show join A (neg B) = neg (diff B A) by
    funext x; simp only [join,neg,diff]; grind, symmetric r] at h
  have g := costSub r sm (diff A B) (diff B A)
  change cost r (diff B A) + cost r (diff A B) ≤ _ at h
  unfold toggle
  omega

/-- Charge a different maximizing cut at each node to the same list of cuts. -/
theorem average (r : Mask α → Nat) (sm : Submod r) (A : Mask α)
    (xs : List (Mask α)) (perm : (xs.map (toggle A)).Perm xs) :
    xs.length * cost r A ≤ 2 * load (cost r) xs := by
  have eq := CutDecay.permSum _ _ (perm.map (cost r))
  suffices xs.length * cost r A ≤ load (cost r) xs + load (cost r) (xs.map (toggle A)) by
    unfold load at *
    omega
  clear perm eq
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := triangle r sm x (toggle A x)
    rw [show toggle x (toggle A x) = A by
      funext y; simp only [toggle,join,diff]; grind] at h
    simp only [List.length_cons, Nat.succ_mul, List.map_cons, load, List.sum_cons] at *
    omega

/-- Any test cut, even one splitting both shores of the working cut.
The first child is a minor of the restriction to A, the second a
minor of the contraction by A, allowing duals on either side. -/
theorem ordered (r : Mask α → Nat) (sm : Submod r) (A X : Mask α)
    (u v : Nat)
    (front : u + r A ≤ r (meet A X) + r (meet A (neg X)))
    (back : v + r A + r (fun _ => True) ≤ r (join A X) + r (join A (neg X))) :
    u + v ≤ cost r X := by
  have := sm A X
  have := sm A (neg X)
  unfold cost
  omega

theorem five (k u v w z t : Nat) (one : u+v ≤ k) (two : w+z ≤ k)
    (residual : t ≤ k) : u+v+w+z+t ≤ 3*k := by omega

/-- Whole-level inequality. The list records node costs on a fixed
test cut. Replace a node by its five children, padding with zeros. -/
theorem level (ks : List α) (charge : α → Nat) (children : α → List Nat)
    (bound : ∀ i ∈ ks, (children i).sum ≤ 3*charge i) :
    (ks.flatMap children).sum ≤ 3*(ks.map charge).sum := by
  induction ks with
  | nil => simp
  | cons x xs ih =>
    have := bound x (by simp)
    have := ih fun y hy => bound y (by simp [hy])
    rw [List.flatMap_cons,List.sum_append,List.map_cons,List.sum_cons]
    omega

/-- With p = 1/D the four samples cost at most n/D labels in
expectation. The two sides each have at most k holes and the
total rank of their four filters is at most 2k. -/
theorem volume (n k D sample residual rank live : Nat) (sampled : D*sample ≤ n)
    (gaps : rank ≤ 2*k) (missing : residual ≤ 2*k+D*rank)
    (size : live ≤ sample+residual) :
    D*live ≤ n + (2*D+2*D*D)*k := by
  have h := Nat.mul_le_mul_left D size
  have g := Nat.mul_le_mul_left D missing
  have e := Nat.mul_le_mul_left D (Nat.mul_le_mul_left D gaps)
  simp only [Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm] at *
  omega

/-- Exchange the order of the two sums without a probability library. -/
theorem sumSwap {β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map fun x => (ys.map (f x)).sum).sum =
    (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => induction ys <;> simp only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,Nat.zero_add] at * <;> assumption
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys h =>
      simp only [List.map_cons,List.sum_cons] at *
      omega

/-- The factor of two for changing cuts is incurred just once.
Each node can choose a different maximizer. -/
theorem frontierAt {β : Type} (nodes : List β) (tests : List (Mask α))
    (nonempty : 0 < tests.length) (rank : β → Mask α → Nat)
    (peak : β → Mask α) (D K : Nat)
    (sub : ∀ i ∈ nodes, Submod (rank i))
    (flip : ∀ i ∈ nodes, (tests.map (toggle (peak i))).Perm tests)
    (fixed : ∀ X ∈ tests, (nodes.map fun i => cost (rank i) X).sum ≤ D*K) :
    (nodes.map fun i => cost (rank i) (peak i)).sum ≤ 2*(D*K) := by
  have a : tests.length * (nodes.map fun i => cost (rank i) (peak i)).sum ≤
      2 * (nodes.map fun i => (tests.map (cost (rank i))).sum).sum := by
    clear fixed
    induction nodes with
    | nil => simp
    | cons i nodes ih =>
      have h := average (rank i) (sub i (by simp)) (peak i) tests (flip i (by simp))
      unfold load at h
      have g := ih (fun y hy => sub y (by simp [hy])) (fun y hy => flip y (by simp [hy]))
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      omega
  rw [sumSwap nodes tests (fun i => cost (rank i))] at a
  have b : (tests.map fun X => (nodes.map fun i => cost (rank i) X).sum).sum ≤
      tests.length * (D*K) := by
    clear flip nonempty a
    induction tests with
    | nil => simp
    | cons X tests ih =>
      have h := fixed X (by simp)
      have g := ih fun Y hy => fixed Y (by simp [hy])
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  apply Nat.le_of_mul_le_mul_left _ nonempty
  rw [Nat.mul_left_comm tests.length 2]
  exact Nat.le_trans a (Nat.mul_le_mul_left _ b)

theorem frontier {β : Type} (nodes : List β) (tests : List (Mask α))
    (nonempty : 0 < tests.length) (rank : β → Mask α → Nat)
    (peak : β → Mask α) (j K : Nat)
    (sub : ∀ i ∈ nodes, Submod (rank i))
    (flip : ∀ i ∈ nodes, (tests.map (toggle (peak i))).Perm tests)
    (fixed : ∀ X ∈ tests, (nodes.map fun i => cost (rank i) X).sum ≤ 3^j*K) :
    (nodes.map fun i => cost (rank i) (peak i)).sum ≤ 2*(3^j*K) :=
  frontierAt nodes tests nonempty rank peak (3^j) K sub flip fixed

end LinearMatroid.DiagonalRepair
