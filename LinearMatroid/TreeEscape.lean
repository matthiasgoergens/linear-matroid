import LinearMatroid.BinaryDiagonal
import LinearMatroid.FractionalClaims

/-! A private pivot for every chosen axis line, and the obstruction
to blocking many untouched sibling claims with a single distribution. -/
namespace LinearMatroid.TreeEscape
open Classical BinaryDiagonal ChainClaims
noncomputable section
variable {α β : Type}

/-- The second basis can change entries only from pivot columns
to nonpivot rows. -/
theorem triangular (A : Matrix α) (xs : List α) (nd : xs.Nodup) (pivot : α → Prop)
    (diag : ∀ i, A i i = true)
    (off : ∀ i j, i ≠ j → A i j = true → ¬pivot i ∧ pivot j) :
    kernelFree A xs := by
  intro v zero
  have read (i : α) (m : i ∈ xs)
      (others : ∀ j ∈ xs, i ≠ j → A i j = true → v j = false) : v i = false := by
    have eq := zero i m
    clear zero
    have aux (l : List α) (sub : l ⊆ xs) (nodup : l.Nodup) :
        dot (A i) v l = if i ∈ l then v i else false := by
      induction l with
      | nil => simp [dot]
      | cons j l ih =>
        obtain ⟨fresh,n⟩ := List.nodup_cons.mp nodup
        rw [dot,ih (fun _ a => sub (.tail _ a)) n]
        by_cases e : i = j
        · subst j; simp [fresh,diag]
        have := others j (sub (.head _)) e
        cases h : A i j <;> simp_all
    rw [aux xs (fun _ a => a) nd, ite_eq_left m] at eq
    exact eq
  have p (i : α) (m : i ∈ xs) (h : pivot i) : v i = false :=
    read i m fun j _ ne a => False.elim ((off i j ne a).1 h)
  exact fun i m => read i m fun j h ne a => p j h (off i j ne a).2

abbrev Word (t : Nat) := Fin t → Fin t

def line {t : Nat} (a : Fin t) (p y : Word t) := ∀ i, i ≠ a → y i = p i

theorem privatePivot {t : Nat} (a b star : Fin t) (p y : Word t)
    (hp : ∀ i, p i = star ↔ i = a) (hy : ∀ i, y i = star ↔ i = b)
    (onLine : line a p y) : y = p := by
  have ba : b = a := by
    apply Classical.byContradiction; intro ne
    have h := (hy b).mpr rfl
    rw [onLine b ne] at h
    exact ne ((hp b).mp h)
  funext i
  by_cases e : i = a
  · exact ((hy i).mpr (e.trans ba.symm)).trans ((hp i).mpr e).symm
  exact onLine i e

/-- A column on a later axis meeting the chosen coordinate must
lie under the specified child. On the same axis it is the target. -/
theorem separate {t : Nat} (a b star : Fin t) (p q y : Word t)
    (pa : p a = star) (qb : q b = star)
    (py : line a p y) (qy : line b q y) :
    b < a ∨ q = p ∨ (a < b ∧ ∀ i, i ≤ a → q i = y i) := by
  rcases Nat.lt_trichotomy b.val a.val with h|h|h
  · exact .inl h
  · have eq : b = a := Fin.ext h
    subst b
    right; left
    funext i
    by_cases e : i = a
    · subst i; exact qb.trans pa.symm
    exact (qy i e).symm.trans (py i e)
  · exact .inr (.inr ⟨h,fun i m => (qy i (by omega)).symm⟩)

inductive Path (R : α → α → Prop) (s : α) : α → Prop
  | refl : Path R s s
  | step {u v} : Path R s u → R u v → Path R s v

/-- Even the transitive closure after arbitrary extra comparisons
cannot leave a forward-closed region with no new tail. -/
theorem confined (old extra : α → α → Prop) (region : α → Prop)
    (closed : ∀ u v, region u → old u v → region v)
    (fresh : ∀ u v, region u → ¬ extra u v)
    {s y : α} (start : region s) (path : Path (fun u v => old u v ∨ extra u v) s y) :
    region y := by
  induction path with
  | refl => exact start
  | step _ e ih => exact e.elim (fun a => closed _ _ ih a) (fun a => False.elim (fresh _ _ ih a))

/-- Repetition encodes any rational distribution on cheap keys. -/
theorem obstruction (claims : List α) (keys : List β) (hit : α → β → Prop)
    (k : Nat) (many : k < claims.length) (pos : 0 < keys.length)
    (disjoint : ∀ y ∈ keys, count claims (fun i => hit i y) ≤ 1)
    (lp : ∀ i ∈ claims, keys.length ≤ k * count keys (hit i)) : False := by
  have lower : claims.length * keys.length ≤ k * (claims.map fun i => count keys (hit i)).sum := by
    clear disjoint many
    induction claims with
    | nil => simp
    | cons i l ih =>
      have a := lp i (.head _)
      have b := ih fun j m => lp j (.tail _ m)
      rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,Nat.mul_add]
      omega
  rw [FractionalClaims.transpose claims keys hit] at lower
  have upper : (keys.map fun y => count claims (fun i => hit i y)).sum ≤ keys.length := by
    clear lower lp pos
    induction keys with
    | nil => simp
    | cons y l ih =>
      have a := disjoint y (.head _)
      have b := ih fun z m => disjoint z (.tail _ m)
      rw [List.map_cons,List.sum_cons,List.length_cons]
      omega
  exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right many pos)
    (Nat.le_trans lower (Nat.mul_le_mul_left k upper))

end
end LinearMatroid.TreeEscape
