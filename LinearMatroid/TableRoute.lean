import LinearMatroid.TableSample

/-! Batched routing through a stored row sample. Using agreement through
a prefix rather than a numerical distance also covers duplicate rows,
including queries indistinguishable on a filtered column set. -/
namespace LinearMatroid.TableRoute
open TableRounds TableSample
variable {α β : Type} {v : α → Nat → β}
variable {x y a b z : α} {i j k : Nat} {keep : Nat → Prop}

/-- Anchor a matches query x at least as long as b does. -/
def beats (v : α → Nat → β) (x a b : α) :=
  ∀ k, agrees v x b k → agrees v x a k

def before (v : α → Nat → β) (x a : α) (i : Nat) :=
  ∀ p, p < i → v x p = v a p

def lookup (v : α → Nat → β) (keep : Nat → Prop) (x a : α) (i : Nat) :=
  keep i ∧ v x i ≠ v a i ∧ ∀ p, p < i → keep p → v x p = v a p

/-- If y improves on the old best a, the query departs the sample
exactly where y does. Only the two anchors a and b matter. -/
theorem improve (yb : first v y b j) (ba : beats v x a b) (bb : beats v y b a)
    (xy : agrees v x y k) (better : ¬ agrees v x a k) :
    first v x a j ∧ before v a b j ∧ v x j = v y j := by
  have jk : j ≤ k := by
    apply Nat.le_of_not_gt
    intro lt
    exact better (ba k fun p l => (xy p l).trans (yb.2 p (by omega)))
  have prev : before v x a j := by
    intro p l
    exact ba p (fun t ht => (xy t (by omega)).trans (yb.2 t (by omega))) p (by omega)
  have diff : v x j ≠ v a j := by
    intro eq
    have matchA : agrees v x a j := by
      intro t ht
      by_cases h : t = j
      · exact h ▸ eq
      · exact prev t (by omega)
    exact yb.1 (bb j (fun t h => (xy t (by omega)).symm.trans (matchA t h)) j (by omega))
  exact ⟨⟨diff,prev⟩, fun p l =>
    (prev p l).symm.trans ((xy p (by omega)).trans (yb.2 p l)), xy j jk⟩

/-- Even a spurious bucket match, caused by an omitted mismatch with a,
preserves the score. -/
theorem safe (yb : first v y b j) (found : lookup v keep x a j)
    (compatible : before v a b j) : beats v x y a := by
  intro k same
  have lt : k < j := Nat.lt_of_not_ge fun h => found.2.1 (same j h)
  exact fun p l => (same p l).trans ((compatible p (by omega)).trans (yb.2 p (by omega)).symm)

/-- The new answer z need only beat a and the rows in one matching
bucket. If no such bucket exists take z = a. -/
theorem route (yb : first v y b j) (ba : beats v x a b) (bb : beats v y b a)
    (known : keep j) (old : beats v x z a)
    (matched : lookup v keep x a j → before v a b j → v x j = v y j → beats v x z y) :
    beats v x z y := by
  intro k xy
  by_cases h : agrees v x a k
  · exact old k h
  obtain ⟨xa,ab,sym⟩ := improve yb ba bb xy h
  exact matched ⟨known,xa.1,fun p l _ => xa.2 p l⟩ ab sym k xy

/-- Restricting to columns that retain the first differences of sample
pairs preserves every best-anchor answer, even for external queries. -/
theorem lift (retained : ∀ i, first v a b i → keep i)
    (best : ∀ j, (∀ p, p ≤ j → keep p → v x p = v b p) →
                 ∀ p, p ≤ j → keep p → v x p = v a p) :
    beats v x a b := by
  intro k xb p hp
  induction p using Nat.strongRecOn with
  | ind p ih =>
    apply Classical.byContradiction
    intro ne
    have ab : first v a b p :=
      ⟨fun eq => ne ((xb p hp).trans eq.symm),fun t l =>
        (ih t l (by omega)).symm.trans (xb t (by omega))⟩
    exact ne (best k (fun t l _ => xb t l) p hp (retained p ab))

end LinearMatroid.TableRoute

namespace LinearMatroid.TableRoute
open TableRounds TableSample
variable {α β : Type} {v : α → Nat → β} {x y a b : α} {i j k : Nat}

/-- A prefix class crossing a departure bucket must include its anchor.
If the prefix reaches the departure then both rows are in that bucket. -/
theorem cross (xa : first v x a i) (yb : first v y b j)
    (ba : beats v x a b) (bb : beats v y b a)
    (xy : agrees v x y k) (apart : ¬ (i = j ∧ agrees v x y i)) :
    agrees v x a k ∧ agrees v y b k ∧ agrees v a b k := by
  have left : agrees v x a k := by
    apply Classical.byContradiction; intro no
    obtain ⟨other,_,_⟩ := improve yb ba bb xy no
    have eq : i = j := by
      rcases Nat.lt_trichotomy i j with lt|eq|gt
      · exact False.elim (xa.1 (other.2 i lt))
      · exact eq
      · exact False.elim (other.1 (xa.2 j gt))
    have le : i ≤ k := Nat.le_of_not_gt fun h => no fun p l => xa.2 p (by omega)
    exact apart ⟨eq,fun p l => xy p (by omega)⟩
  have right : agrees v y b k := bb k (fun p l => (xy p l).symm.trans (left p l))
  exact ⟨left,right,fun p l =>
    (left p l).symm.trans ((xy p l).trans (right p l))⟩

/-- Scaled expectations for the two recursive builds. -/
theorem budget (rows cols sample partialCols kept : Nat)
    (small : 16*sample ≤ rows) (half : 2*partialCols ≤ cols)
    (filter : kept ≤ 2*sample) :
    2*((sample + partialCols) + (sample + kept)) ≤ rows + cols := by omega

end LinearMatroid.TableRoute
