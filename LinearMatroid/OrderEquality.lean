import LinearMatroid.OddPerm

/-! Even arbitrary Boolean tests on *one* of two separated arrays
cannot test equality of their order types with fewer than m! leaves.
Cross comparisons are constants under the separation promise. -/
namespace LinearMatroid.OrderEquality
open OddRank Offline

inductive Tree where
  | answer (b : Bool)
  | ask (right : Bool) (test : IDs → Bool) (yes no : Tree)

def run (x y : IDs) : Tree → Bool
  | .answer b => b
  | .ask right f l r => if f (if right then y else x) then run x y l else run x y r

def depth : Tree → Nat
  | .answer _ => 0
  | .ask _ _ l r => max (depth l) (depth r) + 1

/-- A diagonal fooling set. Only off-diagonal *acceptance* needs
to be excluded at a leaf reached by diagonal inputs. -/
theorem bound (t : Tree) (xs : List IDs) (nd : xs.Nodup)
    (correct : ∀ x ∈ xs, ∀ y ∈ xs, run x y t = true ↔ x = y) :
    xs.length ≤ 2^depth t := by
  induction t generalizing xs with
  | answer b =>
    simp only [depth,Nat.pow_zero]
    cases xs with
    | nil => simp
    | cons x xs =>
      cases xs with
      | nil => simp
      | cons y ys =>
        have a := (correct x (by simp) x (by simp)).mpr rfl
        have e := (correct x (by simp) y (by simp)).mp a
        exact ((List.nodup_cons.mp nd).1 (by simp [e])).elim
  | ask side f l r ih jh =>
    have a := ih (xs.filter f) (nd.filter _) (by
      intro x hx y hy
      obtain ⟨u,p⟩ := List.mem_filter.mp hx
      obtain ⟨v,q⟩ := List.mem_filter.mp hy
      specialize correct x u y v
      cases side <;> simpa [run,p,q] using correct)
    have b := jh (xs.filter (fun z => !(f z))) (nd.filter _) (by
      intro x hx y hy
      obtain ⟨u,p⟩ := List.mem_filter.mp hx
      obtain ⟨v,q⟩ := List.mem_filter.mp hy
      specialize correct x u y v
      simp only [Bool.not_eq_true'] at p q
      cases side <;> simpa [run,p,q] using correct)
    have part (as : List IDs) :
        (as.filter f).length + (as.filter (fun z => !(f z))).length = as.length := by
      induction as with
      | nil => rfl
      | cons z zs ih => cases h : f z <;> simp [h] <;> omega
    have u := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left (depth l) (depth r))
    have v := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right (depth l) (depth r))
    have := part xs
    rw [depth,Nat.pow_succ]
    omega

theorem lower (m : Nat) (t : Tree)
    (ok : ∀ x y : IDs, x.Perm (List.range m) → y.Perm (List.range m) →
      (run x y t = true ↔ x = y)) :
    fact m ≤ 2^depth t := by
  obtain ⟨ps,nd,len,valid⟩ := orders (List.range m) List.nodup_range
  rw [List.length_range] at len
  rw [←len]
  exact bound t ps nd fun x hx y hy => ok x y (valid x hx) (valid y hy)

end LinearMatroid.OrderEquality
