import LinearMatroid.ShuffleBarrier
import LinearMatroid.Noisy

/-! Rank scan for SHARED_PADDING.md. Each packet has rank n on 2n
labels. A pair (m,r) records its selected size and selected rank. -/
namespace LinearMatroid.SharedPadding

def scan (n cap rank : Nat) : List (Nat × Nat) → Nat
  | [] => rank
  | (m,r)::xs => scan n (cap+n) (min (rank+m) (cap+r)) xs

theorem full (n cap : Nat) (t : Nat) :
    scan n cap cap (List.replicate t (2*n,n)) = cap + t*n := by
  induction t generalizing cap with
  | zero => simp [scan]
  | succ t ih =>
    rw [List.replicate_succ,scan,Nat.min_eq_right (by omega),ih,Nat.succ_mul]
    omega

theorem concat (cap a m r : Nat) (card : r ≤ m) (bound : a ≤ cap) :
    min (cap+m) (cap+r) = cap+r ∧ min (a+0) (cap+0) = a := by omega

/-- Sufficient conditions before each packet. -/
def room (n cap used : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (m,r)::xs => used+n ≤ cap ∧ m ≤ r+n ∧ room n (cap+n) (used+m) xs

theorem independent (n cap used : Nat) (xs : List (Nat × Nat))
    (h : room n cap used xs) :
    scan n cap used xs = used + (xs.map Prod.fst).sum := by
  induction xs generalizing cap used with
  | nil => simp [scan]
  | cons p xs ih =>
    obtain ⟨m,r⟩ := p
    simp only [room] at h
    rw [scan,Nat.min_eq_left (by omega),ih _ _ h.2.2]
    simp [Nat.add_assoc]

theorem balanced (n cap used : Nat) (rs : List Nat) (gap : used+n ≤ cap) :
    room n cap used (rs.map (fun r => (n,r))) := by
  induction rs generalizing cap used with
  | nil => trivial
  | cons r rs ih =>
    simp only [List.map,room]
    exact ⟨gap,by omega,ih _ _ (by omega)⟩

theorem finish (rank used d : Nat) (size : used+d = rank) :
    min (used+d) (rank+0) = rank := by omega

theorem prefixExcess (n k cap m r : Nat) (pad : n ≤ k) (low : m ≤ n+r)
    (high : r ≤ n) (card : r ≤ m) :
    let size := k + 2*cap + m
    size ≤ 2*(k+cap+r) ∧ 2*(k+cap+r) ≤ size + (k+n) := by
  intro size
  omega

theorem deviation (n j used : Nat) (bad : 4*n+j*n < used+n) :
    (4*n+2*(j*n)) + 2*n < 2*used := by omega

theorem projection (whole middle dummy losses penalty target : Nat)
    (split : whole ≤ middle+dummy)
    (score : target+dummy+penalty*losses ≤ whole) :
    target+penalty*losses ≤ middle := by omega

end LinearMatroid.SharedPadding

namespace LinearMatroid.SharedPadding
open LocalOrder Freeze Noisy Classical
noncomputable section
variable {α : Type}

/-- A and B are the two terms in the free product minimum.
Their gap shifts towards B under inclusion. Marginals on the first
term dominate those on the second, and each individually decreases. -/
theorem gate (a b c d i j u v : Nat) (gap : a+d ≤ c+b)
    (unit : i ≤ 1) (left : j ≤ i) (right : v ≤ u) (mi : u ≤ i) (mj : v ≤ j) :
    min a b ≤ min (a+i) (b+j) ∧ min (a+i) (b+j) ≤ min a b + 1 ∧
    min (c+u) (d+v) + min a b ≤ min (a+i) (b+j) + min c d := by omega

def dist (R : Mask α) (P : α → List α → Prop) (xs : List α) :=
  tally (fun x t => ¬ (R x ↔ P x t)) xs

/-- Missing winner count plus false positives, in additive form. -/
theorem balance (R : Mask α) (P : α → List α → Prop) (xs : List α) :
    dist R P xs + sizeOfMask R xs = 2*mistakes R P xs + tally P xs := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    simp only [dist,sizeOfMask,mistakes,tally] at *
    grind

/-- Even dependent winner guesses work. -/
theorem contractBits (M : Rank α) (C A W R : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) (live : Sub W A) (apart : ∀ x, W x → ¬ R x) :
    dist (join W R) (pick M C A) xs ≤ 2*mistakes W (pick M C A) xs +
      dist R (pick M (join C W) (fun x => A x ∧ ¬ W x)) xs := by
  let D : Mask α := fun x => A x ∧ ¬ W x
  have a := total M C A xs
  have b := total M (join C W) D xs
  have c := total M C W xs
  have eq : pool (join C W) D xs = pool C A xs := by
    funext x
    have := live x
    simp only [pool,seen,join,D,full]
    grind
  rw [eq] at b
  rw [show pool C W xs = join C W by funext x; simp [pool,seen,join,full]] at c
  have count (ys : List α) : sizeOfMask (join W R) ys = sizeOfMask W ys + sizeOfMask R ys ∧
      tally (pick M C W) ys ≤ sizeOfMask W ys := by
    induction ys with
    | nil => exact ⟨rfl,Nat.le_refl _⟩
    | cons x t ih =>
      have := apart x
      simp only [sizeOfMask,tally,join,pick] at *
      grind
  have := count xs
  have := balance (join W R) (pick M C A) xs
  have := balance R (pick M (join C W) D) xs
  have h := Noisy.force M C A W R xs
  unfold D at *
  omega

theorem deleteBits (M : Rank α) (C A W R : Mask α) (xs : List α) :
    dist R (pick M C A) xs ≤ 2*mistakes W (fun x t => ¬pick M C A x t) xs +
      dist R (pick M C (fun x => A x ∧ ¬ W x)) xs := by
  let D : Mask α := fun x => A x ∧ ¬ W x
  have a := total M C A xs
  have b := total M C D xs
  have le := total M (pool C D xs) A xs
  rw [show pool (pool C D xs) A xs = pool C A xs by
    funext y; simp only [pool,seen,D]; grind] at le
  have cnt (ys : List α) :
      mistakes R (pick M C A) ys + tally (pick M C A) ys ≤
      mistakes W (fun x t => ¬ pick M C A x t) ys +
      mistakes R (pick M C D) ys + tally (pick M C D) ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have sub (h : pick M C A x t) (nw : ¬ W x) : pick M C D x t :=
        ⟨⟨h.1,nw⟩,Rank.smaller (fun _ e => e.imp_right (fun z => ⟨z.1,z.2.1⟩)) h.2⟩
      simp only [mistakes,tally] at ih ⊢
      grind
  have := cnt xs
  have := balance R (pick M C A) xs
  have := balance R (pick M C D) xs
  change _ ≤ _ + dist R (pick M C D) xs
  omega

end
end LinearMatroid.SharedPadding
