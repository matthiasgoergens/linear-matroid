import LinearMatroid.JointForest

/-! A finite Ingleton certificate for minors of repeated unions. -/
namespace LinearMatroid.UnionObstruction
open PacketGreedy

structure Row where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  deriving DecidableEq

def get (x : Row) (i : Fin 5) : Bool :=
  match i.val with
  | 0 => x.a
  | 1 => x.b
  | 2 => x.c
  | 3 => x.d
  | _ => x.e

def count (x : Row) :=
  (x.a).toNat + (x.b).toNat + (x.c).toNat + (x.d).toNat + (x.e).toNat
def incl (x y : Row) : Prop := ∀ i, get x i = true → get y i = true
instance (x y : Row) : Decidable (incl x y) := by unfold incl; infer_instance

/-- Input columns AB AC AD BC BD. Output columns A B CD ABC ABD. -/
def phi (x : Row) : Row :=
  match count x with
  | 0 => ⟨false,false,false,false,false⟩
  | 1 => if x.c || x.e then ⟨false,false,false,false,true⟩
         else ⟨false,false,false,true,false⟩
  | 2 => if x.b && x.d then ⟨false,false,true,true,false⟩
         else if x.c && x.e then ⟨false,false,true,false,true⟩
         else ⟨false,false,false,true,true⟩
  | 3 => if x.a && x.b && x.c then ⟨true,false,false,true,true⟩
         else if x.a && x.d && x.e then ⟨false,true,false,true,true⟩
         else ⟨false,false,true,true,true⟩
  | 4 => if x.a && x.d && x.e then ⟨false,true,true,true,true⟩
         else ⟨true,false,true,true,true⟩
  | _ => ⟨true,true,true,true,true⟩

theorem traces :
    phi ⟨true,true,true,false,false⟩ = ⟨true,false,false,true,true⟩ ∧
    phi ⟨true,false,false,true,true⟩ = ⟨false,true,false,true,true⟩ ∧
    phi ⟨false,true,false,true,false⟩ = ⟨false,false,true,true,false⟩ ∧
    phi ⟨false,false,true,false,true⟩ = ⟨false,false,true,false,true⟩ := by
  decide

theorem preserve (x : Row) : count (phi x) = count x := by
  rcases x with ⟨a,b,c,d,e⟩
  revert a b c d e
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem mono (x y : Row) : incl x y → incl (phi x) (phi y) := by
  rcases x with ⟨a,b,c,d,e⟩
  rcases y with ⟨f,g,h,i,j⟩
  revert a b c d e f g h i j
  decide +kernel

theorem transfer {α : Type} (s : Slack α) (xs : List α) (full : ∀ i, i ∈ xs)
    (empty : s.val (fun _ => False) = 0) (top : s.val (fun _ => True) = 0)
    (rows : α → Row) (tight : ∀ k, s.val (fun i => get (rows i) k = true) = 0)
    (k : Fin 5) : s.val (fun i => get (phi (rows i)) k = true) = 0 := by
  apply (JointForest.tight s xs full empty top _).mpr
  intro i j hi dep
  exact mono _ _ (fun l hl => dep _ (tight l) hl) k hi

theorem gap (u v i j : Nat) (sum : u+v=4)
    (join : j=3) (multiple : u+v=i+j ∨ i+j+2 ≤ u+v) : i=1 := by omega

end LinearMatroid.UnionObstruction
