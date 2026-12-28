import Std

/-! The local binary map after contracting z, p+u+z and q+v+z.
Coordinates p,q,r are on the boundary. -/
namespace LinearMatroid.TripleBoundary

structure Vec where
  p : Bool
  q : Bool
  r : Bool
  u : Bool
  v : Bool
  z : Bool

def add (x y : Vec) : Vec :=
  ⟨x.p ^^ y.p, x.q ^^ y.q, x.r ^^ y.r, x.u ^^ y.u, x.v ^^ y.v, x.z ^^ y.z⟩

def project (x : Vec) := (x.p ^^ x.u, x.q ^^ x.v, x.r)
def early (a b c : Bool) : Vec := ⟨a,b,false,a,b,a ^^ b ^^ c⟩
def late : Vec := ⟨false,false,true,true,true,false⟩

theorem kernel (x : Vec) :
    project x = (false,false,false) ↔ x = early x.u x.v (x.u ^^ x.v ^^ x.z) := by
  cases x with
  | mk p q r u v z =>
    simp [project, early]
    revert p q r u v z; decide

theorem injective (a b c d e f : Bool) :
    early a b c = early d e f ↔ a = d ∧ b = e ∧ c = f := by
  simp [early]
  revert a b c d e f; decide

theorem eliminate (x : Vec) (a b c : Bool) :
    project (add x (early a b c)) = project x := by
  simp [project,add,early]
  cases x with
  | mk p q r u v z => revert p q r u v z a b c; decide

theorem triple : project late = (true,true,true) := rfl

end LinearMatroid.TripleBoundary
