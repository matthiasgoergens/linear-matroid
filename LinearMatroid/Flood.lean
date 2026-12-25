import LinearMatroid.Seal
import LinearMatroid.SharedPrices

namespace LinearMatroid.Flood
variable {α : Type}

/-- The decoder may take the UNION of all edge lists of the indicated
degrees. Every possible edge stays inside a true block. -/
def possible (E : List (α × α)) (edge : α → α → Prop) (x y : α) :=
  ∃ F : List (α × α), (x,y) ∈ F ∧
    (∀ e ∈ F, edge e.1 e.2) ∧
    (F.map Prod.fst).Perm (E.map Prod.fst) ∧
    (F.map Prod.snd).Perm (E.map Prod.snd)

theorem unionSafe (E : List (α × α)) (edge : α → α → Prop)
    (block : α → Nat)
    (forward : ∀ x y, edge x y → block x ≤ block y)
    (inside : ∀ e ∈ E, block e.1 = block e.2)
    (x y : α) (can : possible E edge x y) : block x = block y := by
  obtain ⟨F,h,ok,a,b⟩ := can
  exact Seal.noCross block E F inside (fun e he => forward _ _ (ok e he)) a b (x,y) h

theorem unionHit (E : List (α × α)) (edge : α → α → Prop)
    (ok : ∀ e ∈ E, edge e.1 e.2)
    (x y : α) (h : (x,y) ∈ E) : possible E edge x y :=
  ⟨E,h,ok,List.Perm.refl _,List.Perm.refl _⟩

/-- Flood from an outsider seed. When going to a winner, exclude
vertices of already decoded blocks. In the other direction compare a
known lower anchor to the trigger, or use a degree witness. -/
inductive Reach (edge : α → α → Prop) (active : α → Prop)
    (bad : α → Prop) (lower : α → Nat) (t : Nat)
    (allowed : α → α → Prop) (root : α) : α → Prop
  | seed : Reach edge active bad lower t allowed root root
  | back {x y} : Reach edge active bad lower t allowed root y →
      edge x y → active x → Reach edge active bad lower t allowed root x
  | forth {x y} : Reach edge active bad lower t allowed root x →
      edge x y → ((¬bad y ∧ lower y < t) ∨ allowed x y) →
      Reach edge active bad lower t allowed root y

/-- A rooted tree in the block. Only forward tree edges ending at
bad outsiders require transmission. -/
inductive InTree (edge cert : α → α → Prop) (bad : α → Prop)
    (root : α) : α → Prop
  | seed : InTree edge cert bad root root
  | back {x y} : InTree edge cert bad root y → edge x y → InTree edge cert bad root x
  | forth {x y} : InTree edge cert bad root x → edge x y →
      (bad y → cert x y) → InTree edge cert bad root y

theorem decode (edge allowed cert : α → α → Prop) (active bad : α → Prop)
    (block lower : α → Nat) (t i : Nat) (root : α)
    (seed : block root = i)
    (forward : ∀ x y, edge x y → block x ≤ block y)
    (remaining : ∀ x, active x ↔ i ≤ block x)
    (safe : ∀ x y, allowed x y → block x = block y)
    (hit : ∀ x y, cert x y → allowed x y)
    (cross : ∀ x y, edge x y → block x = i → i < block y → ¬bad y → t ≤ lower y)
    (early : ∀ x y, edge x y → block y = i → ¬bad y → lower y < t)
    (sub : α → α → Prop) (incl : ∀ x y, sub x y → edge x y)
    (tree : ∀ x, InTree sub cert bad root x ↔ block x = i)
    (v : α) : Reach edge active bad lower t allowed root v ↔ block v = i := by
  constructor
  · intro h
    induction h with
    | seed => exact seed
    | @back x y _ e a ih =>
      have := forward x y e
      have := (remaining x).mp a
      omega
    | @forth x y _ e f ih =>
      rcases f with ⟨g,lt⟩ | a
      · have := forward x y e
        have := cross x y e ih
        apply Classical.byContradiction
        intro ne
        exact Nat.not_lt_of_ge (this (by omega) g) lt
      · exact (safe x y a).symm.trans ih
  · intro h
    have path := (tree v).mpr h
    clear h
    induction path with
    | seed => exact .seed
    | @back x y p e ih =>
      have a := (tree x).mp (.back p e)
      exact .back ih (incl x y e) ((remaining x).mpr (by omega))
    | @forth x y p e c ih =>
      have a := (tree y).mp (.forth p e c)
      by_cases h : bad y
      · exact .forth ih (incl x y e) (.inr (hit x y (c h)))
      · exact .forth ih (incl x y e) (.inl ⟨h,early x y (incl x y e) a h⟩)

end LinearMatroid.Flood

namespace LinearMatroid.Flood

/-- One population for each pass. The previous pass pays for the
vertices where a stamp cannot be used. -/
theorem passBound (r : Nat → Nat) (k D V : Nat)
    (init : r 0 ≤ V)
    (step : ∀ i, i < k → 65536 * r (i+1) ≤ D + 3 * r i) :
    2^k * (32768*r k) ≤ 2^k * D + 32768*V := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    specialize ih (fun i hi => step i (by omega))
    have h := Nat.mul_le_mul_left (2^k) (step k (by omega))
    rw [Nat.mul_add,Nat.mul_left_comm _ 65536,Nat.mul_left_comm _ 3] at h
    rw [Nat.mul_left_comm _ 32768] at ih
    rw [Nat.pow_succ,Nat.mul_right_comm _ 2 D,Nat.mul_right_comm _ 2 (32768*r _),
        Nat.mul_left_comm (2^k) 32768]
    omega

theorem lastPass (r : Nat → Nat) (k n t j V : Nat)
    (init : r 0 ≤ V)
    (step : ∀ i, i < k → 65536 * r (i+1) ≤ 16*n + j + 3*t + 3*r i)
    (size : 16384*V ≤ 2^k*n)
    (patch : j ≤ 2*(r k+t)) : 32766*r k ≤ 18*n+5*t := by
  have b := passBound r k (16*n+j+3*t) V init step
  have a : 32768*r k ≤ (16*n+j+3*t)+2*n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^k by exact Nat.pow_pos (by decide))
    rw [Nat.mul_add _ _ (2*n),Nat.mul_left_comm _ 2 n]
    omega
  omega

theorem finish (n t r misses : Nat) (last : 32766*r ≤ 18*n+5*t)
    (reserve : 1024*t ≤ n) (loss : misses ≤ r+t) : 96*misses ≤ n := by omega

end LinearMatroid.Flood
