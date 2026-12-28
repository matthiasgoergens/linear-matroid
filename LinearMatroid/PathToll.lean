import Std

/-! A split of mass m may cost a fraction of one bit per label.
Use a common denominator D for all path allowances. A many-way
split can be represented by a charged node and free binary forks. -/
namespace LinearMatroid.PathToll

inductive Plan where
  | leaf (size : Nat)
  | pay (bits : Nat) (next : Plan)
  | fork (left right : Plan)

open Plan

def mass : Plan → Nat
  | leaf s => s
  | pay _ t => mass t
  | fork l r => mass l + mass r

/-- Retain every affordable initial segment. The plan can include
empty branches, whose positive charges are always refused. -/
def prune (D : Nat) : Plan → Nat → Plan
  | leaf s, _ => leaf s
  | pay c t, fuel =>
      if c * D ≤ fuel * mass t then
        pay c (prune D t (fuel - (c * D + mass t - 1) / mass t))
      else leaf (mass t)
  | fork l r, fuel => fork (prune D l fuel) (prune D r fuel)

def bill : Plan → Nat
  | leaf _ => 0
  | pay c t => c + bill t
  | fork l r => bill l + bill r

theorem preserve (D : Nat) (t : Plan) (fuel : Nat) :
    mass (prune D t fuel) = mass t := by
  induction t generalizing fuel with
  | leaf => rfl
  | fork l r hl hr => simp [prune,mass,hl,hr]
  | pay c t ih => simp only [prune]; split <;> simp [mass,ih]

theorem bound (D : Nat) (t : Plan) (fuel : Nat) :
    bill (prune D t fuel) * D ≤ fuel * mass t := by
  induction t generalizing fuel with
  | leaf => simp [prune,bill]
  | fork l r hl hr =>
    simp only [prune,bill,mass,Nat.add_mul,Nat.mul_add]
    exact Nat.add_le_add (hl _) (hr _)
  | pay c t ih =>
    simp only [prune,mass]
    split
    next h =>
      simp only [bill,Nat.add_mul]
      apply Nat.le_trans (Nat.add_le_add_left (ih _) _)
      rw [Nat.sub_mul]
      by_cases z : mass t = 0
      · simp [z] at h ⊢; exact h
      have p : 0 < mass t := by omega
      have e := Nat.mod_add_div (c*D + mass t - 1) (mass t)
      have f := Nat.mod_lt (c*D + mass t - 1) p
      rw [Nat.mul_comm (mass t)] at e
      omega
    next => simp [bill]

/-- A path requests a particular terminal group, with exact fee per
label at each paid node (D divisible by all positive masses). -/
inductive Reaches (D : Nat) : Plan → Nat → Nat → Prop where
  | done (s : Nat) : Reaches D (leaf s) s 0
  | step {c t s cost fee} (pos : 0 < mass t)
      (share : c * D = fee * mass t) (h : Reaches D t s cost) :
      Reaches D (pay c t) s (fee + cost)
  | left {l r s cost} (h : Reaches D l s cost) : Reaches D (fork l r) s cost
  | right {l r s cost} (h : Reaches D r s cost) : Reaches D (fork l r) s cost

theorem keeps {D : Nat} {t : Plan} {s cost : Nat} (h : Reaches D t s cost)
    (fuel : Nat) (ok : cost ≤ fuel) : Reaches D (prune D t fuel) s cost := by
  induction h generalizing fuel with
  | done => exact .done _
  | left _ ih => exact .left (ih fuel ok)
  | right _ ih => exact .right (ih fuel ok)
  | @step c t s cost fee pos share _ ih =>
    have fit : c * D ≤ fuel * mass t := by
      rw [share]; exact Nat.mul_le_mul_right _ (by omega)
    have cap : (c * D + mass t - 1) / mass t ≤ fee := by
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul pos,Nat.succ_mul,← share]
      omega
    rw [prune,ite_eq_left fit]
    exact .step (by rwa [preserve]) (by rwa [preserve]) (ih _ (by omega))

end LinearMatroid.PathToll

namespace LinearMatroid.PathToll
/-- A frontier stores its total depth-code length. Each step replaces
one current node by its children, paying only for positive net growth. -/
def fees (credit : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (digits,next)::xs => (digits + next - credit) + fees next xs

def expense (credit : Nat) : List (Nat × Nat) → Nat
  | [] => credit
  | (digits,next)::xs => digits + expense next xs

theorem reserve (steps : List (Nat × Nat)) (initial : Nat) :
    expense initial steps ≤ initial + fees initial steps := by
  induction steps generalizing initial with
  | nil => simp [expense,fees]
  | cons a xs ih =>
    rcases a with ⟨digits,next⟩
    simp only [expense,fees]
    have := ih next
    omega
end LinearMatroid.PathToll
