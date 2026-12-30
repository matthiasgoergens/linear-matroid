import Std

/-! Corrected scores for matrix translations. A table entry contributes
a bilinear term for one ordered pair of coordinates. -/
namespace LinearMatroid.MatrixRounds

structure Term where
  a : Int
  x : Int
  y : Int
  u : Int
  v : Int

def loss (e : Term) :=
  e.a * (e.x*e.y - e.x*e.v - e.u*e.y + e.u*e.v)

def energy (e : Term) := (e.x-e.u)^2 + (e.y-e.v)^2

theorem identity (e : Term) :
    loss e = e.a * ((e.x-e.u)*(e.y-e.v)) := by
  unfold loss
  grind

theorem lower (e : Term) (lo : -1 ≤ e.a) (hi : e.a ≤ 1) :
    0 ≤ 2*loss e + energy e := by
  have h := Int.sq_nonneg ((e.x-e.u)+(e.y-e.v))
  have k := Int.sq_nonneg ((e.x-e.u)-(e.y-e.v))
  rw [identity]
  unfold energy
  have cases : e.a = -1 ∨ e.a = 0 ∨ e.a = 1 := by omega
  rcases cases with c|c|c <;> rw [c] <;> grind

theorem total (es : List Term) (bound : ∀ e ∈ es, -1 ≤ e.a ∧ e.a ≤ 1) :
    0 ≤ 2 * (es.map loss).sum + (es.map energy).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.forall_mem_cons] at bound
    have := lower e bound.1.1 bound.1.2
    specialize ih bound.2
    simp only [List.map_cons,List.sum_cons]
    omega

/-- The diagonal term dominates every perturbation of size one. -/
theorem strict (es : List Term) (bound : ∀ e ∈ es, -1 ≤ e.a ∧ e.a ≤ 1)
    (d norm : Int) (diff : 0 < norm)
    (pairs : (es.map energy).sum = 2*d*norm) :
    0 < (d+1)*norm + (es.map loss).sum := by
  have h := total es bound
  rw [pairs,show 2*d*norm = 2*(d*norm) by grind] at h
  rw [Int.add_mul,Int.one_mul]
  omega

/-- The vertex correction cancels the translation in its own direction.
The four numbers are respectively v'Av, v'Au, u'Av and u'Au. -/
def changeScore (xx xu uu : Int) := 2*xu - uu - xx

theorem increment (xx xu ux uu : Int) (symm : xu = ux) :
    changeScore xx xu uu = -(xx - xu - ux + uu) := by
  unfold changeScore
  omega

theorem own (xx : Int) : changeScore xx xx xx = 0 := by
  unfold changeScore
  omega

/-- Counting binary matrices via a spanning family of m-r columns. -/
theorem codeSlack (m r bits : Nat) (small : r ≤ m) (gap : m+bits ≤ r*r) :
    m + m*(m-r) + r*(m-r) + bits ≤ m*m := by
  have a : m*(m-r)+r*(m-r)+r*r = m*m := by
    have e := Nat.sub_add_cancel small
    calc
      _ = ((m-r)+r)*((m-r)+r) := by rw [e] <;> grind
      _ = _ := by rw [e]
  omega

end LinearMatroid.MatrixRounds
