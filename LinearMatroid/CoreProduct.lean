import LinearMatroid.MatchingAdvice

/-! Deterministic trees on two independent order intervals.
Queries between intervals have public answers on these inputs.
See CORE_PRODUCT.md. -/
namespace LinearMatroid.CoreProduct
open MatchingAdvice
variable {I J A B Q R : Type}

inductive Tree (Q A : Type) where
  | leaf (a : A)
  | ask (q : Q) (next : Bool → Tree Q A)

def run (e : Q → Bool) : Tree Q A → A
  | .leaf a => a
  | .ask q t => run e (t (e q))

def cost (e : Q → Bool) : Tree Q A → Nat
  | .leaf _ => 0
  | .ask q t => 1 + cost e (t (e q))

inductive Test (Q R : Type) where
  | left (q : Q)
  | right (r : R)
  | cross (b : Bool)

abbrev Both (Q R A B : Type) := Tree (Test Q R) (A × B)

def eval (x : Q → Bool) (y : R → Bool) : Test Q R → Bool
  | .left q => x q
  | .right r => y r
  | .cross b => b

def first (y : R → Bool) : Both Q R A B → Tree Q A
  | .leaf a => .leaf a.1
  | .ask (.left q) t => .ask q (fun b => first y (t b))
  | .ask (.right r) t => first y (t (y r))
  | .ask (.cross b) t => first y (t b)

def second (x : Q → Bool) : Both Q R A B → Tree R B
  | .leaf a => .leaf a.2
  | .ask (.left q) t => second x (t (x q))
  | .ask (.right r) t => .ask r (fun b => second x (t b))
  | .ask (.cross b) t => second x (t b)

def extra (x : Q → Bool) (y : R → Bool) : Both Q R A B → Nat
  | .leaf _ => 0
  | .ask (.left q) t => extra x y (t (x q))
  | .ask (.right r) t => extra x y (t (y r))
  | .ask (.cross b) t => 1 + extra x y (t b)

theorem restrictTree (x : Q → Bool) (y : R → Bool) (t : Both Q R A B) :
    (run x (first y t),run y (second x t)) = run (eval x y) t ∧
    cost x (first y t) + cost y (second x t) + extra x y t = cost (eval x y) t := by
  induction t with
  | leaf => simp [first,second,run,cost,extra]
  | ask q t ih =>
    cases q <;> simp only [first,second,run,cost,eval,extra] <;> grind

private theorem linear (l : List I) (f g : I → Nat) (k : Nat)
    (h : ∀ i, f i + k ≤ g i) : mass l f + l.length * k ≤ mass l g := by
  induction l with
  | nil => simp [mass]
  | cons a l ih =>
    simp only [mass,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul] at *
    specialize h a
    omega

/-- A common denominator d for the two lower bounds. Multisets of
inputs implement rational priors, with no restriction on support. -/
theorem product (X : List I) (Y : List J) (x : I → Q → Bool) (y : J → R → Bool)
    (a : I → A) (b : J → B) (d u v k : Nat)
    (hardX : ∀ t : Tree Q A, (∀ i, run (x i) t = a i) →
      X.length * u ≤ mass X (fun i => d * cost (x i) t))
    (hardY : ∀ t : Tree R B, (∀ j, run (y j) t = b j) →
      Y.length * v ≤ mass Y (fun j => d * cost (y j) t))
    (t : Both Q R A B)
    (ok : ∀ i j, run (eval (x i) (y j)) t = (a i,b j))
    (pay : ∀ i j, k ≤ extra (x i) (y j) t) :
    X.length * Y.length * (u + v + d*k) ≤
      mass X (fun i => mass Y (fun j => d * cost (eval (x i) (y j)) t)) := by
  let f (i : I) (j : J) := d * cost (x i) (first (y j) t)
  have l (j : J) : X.length * u ≤ mass X (fun i => f i j) :=
    hardX (first (y j) t) (fun i => congrArg Prod.fst
      ((restrictTree (x i) (y j) t).1.trans (ok i j)))
  have r (i : I) := hardY (second (x i) t) (fun j => congrArg Prod.snd
      ((restrictTree (x i) (y j) t).1.trans (ok i j)))
  have low : Y.length * (X.length * u) ≤ mass Y (fun j => mass X (fun i => f i j)) := by
    clear r hardY
    induction Y with
    | nil => simp [mass]
    | cons j ys ih =>
      simp only [mass,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul] at *
      specialize l j
      omega
  rw [← swap X Y f] at low
  have step (i : I) : mass Y (f i) + Y.length * (v + d*k) ≤
      mass Y (fun j => d * cost (eval (x i) (y j)) t) := by
    specialize r i
    rw [Nat.mul_add,← Nat.add_assoc]
    apply Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left r _) _)
    clear low l hardY r
    induction Y with
    | nil => simp [mass]
    | cons j ys ih =>
      have h := Nat.mul_le_mul_left d (pay i j)
      have p := congrArg (d * ·) (restrictTree (x i) (y j) t).2
      simp only [mass,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,
        f,Nat.mul_add] at *
      omega
  have z := linear X _ _ _ step
  rw [← Nat.mul_assoc, Nat.mul_comm Y.length X.length] at low
  rw [Nat.add_assoc u, Nat.mul_add, Nat.mul_assoc X.length Y.length (v + d*k)]
  omega

/-- Linear description of the closing order when choices of witness
size s are indexed by c*s bits. Use s-1 ones and a zero for s. -/
theorem header (c : Nat) (l : List (Nat × Nat)) (le : ∀ p ∈ l, p.1 ≤ p.2) :
    (l.map (fun p => p.1 + c*p.1)).sum ≤ (1+c)*(l.map Prod.snd).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨h,rest⟩ := List.forall_mem_cons.mp le
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (by simpa [Nat.add_mul] using Nat.mul_le_mul_left (1+c) h) (ih rest)

/-- In a minimal witness, sorting each s-element core uses at most
s*d comparisons per core. Adding two connectors per core lowers the
average cost by at most one if 2*d ≤ s. Costs may be scaled by q. -/
theorem dilution (s t d q core whole n : Nat)
    (small : 2*d ≤ s) (size : n ≤ t*s + 2*t) (sort : core ≤ t*s*(q*d))
    (productBound : core ≤ whole) :
    core*n ≤ (whole + q*n)*(t*s) := by
  by_cases h : n ≤ t*s
  · exact Nat.mul_le_mul (by omega) h
  have a := Nat.mul_le_mul_left core size
  have b := Nat.mul_le_mul_right (2*t) sort
  have c : d*(2*t) ≤ n := by
    rw [Nat.mul_left_comm,Nat.mul_comm d t,Nat.mul_left_comm]
    have := Nat.mul_le_mul_left t small
    omega
  have z : t*s*(q*d)*(2*t) ≤ q*n*(t*s) := by
    rw [Nat.mul_assoc (t*s),Nat.mul_assoc q,Nat.mul_comm (t*s)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left q c)
  rw [Nat.mul_add] at a
  rw [Nat.add_mul]
  have := Nat.mul_le_mul_right (t*s) productBound
  omega

end LinearMatroid.CoreProduct
