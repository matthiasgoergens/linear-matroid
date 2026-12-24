import Std

/-! Two independent Bernoulli(1/16) masks. We keep the common
denominator 256^n implicit and use natural-valued test functions. -/
namespace LinearMatroid.StarEntropy

abbrev Mask := List (Bool × Bool)
abbrev Score := List Bool → Nat

def avg : Nat → (Mask → Nat) → Nat
  | 0, f => f []
  | n+1, f =>
    225 * avg n (fun s => f ((false,false)::s)) +
    15 * avg n (fun s => f ((false,true)::s)) +
    15 * avg n (fun s => f ((true,false)::s)) +
    avg n (fun s => f ((true,true)::s))

theorem swap (n : Nat) (f : Score) :
    avg n (fun s => f (s.map Prod.fst)) =
    avg n (fun s => f (s.map Prod.snd)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [avg,List.map_cons]
    have u := ih (fun s => f (false::s))
    have v := ih (fun s => f (true::s))
    simp only [u,v]
    omega

/-- Score a row i outside A using the mask A, optionally requiring i in T. -/
def left (filterT : Bool) : Nat → Score → Mask → Nat
  | _, _, [] => 0
  | 0, f, (a,t)::s =>
    if !a && (!filterT || t) then f (false::s.map Prod.fst) else 0
  | i+1, f, (a,_)::s => left filterT i (fun l => f (a::l)) s

/-- Score i in T minus A using T with i removed. -/
def right : Nat → Score → Mask → Nat
  | _, _, [] => 0
  | 0, f, (a,t)::s => if !a && t then f (false::s.map Prod.snd) else 0
  | i+1, f, (_,t)::s => right i (fun l => f (t::l)) s

theorem zeroAvg (n : Nat) : avg n (fun _ => 0) = 0 := by
  induction n <;> simp_all [avg]

theorem overlap (n i : Nat) (f : Score) :
    avg n (left true i f) = avg n (right i f) ∧
    16 * avg n (left true i f) = avg n (left false i f) := by
  induction n generalizing i f with
  | zero => simp [avg,left,right]
  | succ n ih =>
    cases i with
    | zero =>
      simp only [avg,left,right,Bool.not_false,Bool.not_true,Bool.false_or,
        Bool.true_or,Bool.true_and,Bool.false_and,ite_true, Bool.false_eq_true,
        ite_false,zeroAvg]
      have h := swap n (fun s => f (false::s))
      omega
    | succ i =>
      have u := ih i (fun s => f (false::s))
      have v := ih i (fun s => f (true::s))
      simp only [avg,left,right,u.1,v.1,← u.2,← v.2]
      have d (g : Score) : avg n (fun s => right i g s) = avg n (right i g) := rfl
      simp only [d]
      omega

abbrev Rows := List (Nat × Score)

def cost (n : Nat) (g : Nat → Score → Mask → Nat) (xs : Rows) :=
  (xs.map fun x => avg n (g x.1 x.2)).sum

theorem sumOverlap (n : Nat) (xs : Rows) :
    cost n (left true) xs = cost n right xs ∧
    16 * cost n (left true) xs = cost n (left false) xs := by
  induction xs with
  | nil => simp [cost]
  | cons x xs ih =>
    have h := overlap n x.1 x.2
    simp only [cost,List.map_cons,List.sum_cons] at *
    omega

/-- Given the chain rule, data processing, and the two account savings
in common units, charge n k to n plus 256 times the potential drop.
The two score lists are the marginal row and report entropies. -/
theorem splitCost (size : Nat) (rows reports : Rows)
    (n work joint sample inter residual parent children : Nat)
    (minimal : work ≤ n + 16 * cost size (left false) reports)
    (processing : cost size (left true) reports + residual ≤
      joint + cost size (left true) rows)
    (chain : cost size right rows + inter ≤ sample)
    (saving : children + joint + sample ≤ parent + inter + residual) :
    work + 256 * children ≤ n + 256 * parent := by
  have u := sumOverlap size rows
  have v := sumOverlap size reports
  omega

/-- Two strip splits nested inside one row split. -/
theorem roundCost (n w x y parent a b c d : Nat)
    (row : w + 256*(a+b) ≤ n + 256*parent)
    (pilot : x + 256*c ≤ n + 256*a)
    (repair : y + 256*d ≤ n + 256*b) :
    w+x+y + 256*(c+d) ≤ 3*n + 256*parent := by omega

theorem volume (n rows cols sides : Nat)
    (hr : 16*rows ≤ 2*n) (hc : 16*cols ≤ 4*n)
    (pad : sides ≤ 2*rows + cols) : 2*sides ≤ n := by omega

theorem telescope (n sides parent children work later : Nat)
    (drop : work + 256*children ≤ 3*n + 256*parent)
    (half : 2*sides ≤ n) (ih : later ≤ 6*sides + 256*children) :
    work + later ≤ 6*n + 256*parent := by omega

end LinearMatroid.StarEntropy
