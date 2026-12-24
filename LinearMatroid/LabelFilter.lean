import LinearMatroid.SampleCut
import LinearMatroid.Freeze

/-! One sampling coin per weight label. Occurrences on the matroid ground
type β need not have distinct labels. The cheaper labels are in the tail. -/
namespace LinearMatroid.LabelFilter
open Classical SampleCut Freeze LocalOrder
noncomputable section
variable {α β : Type}

def liftSet (key : β → α) (A : Mask α) : Mask β := fun y => A (key y)
def bucket (key : β → α) (x : α) : Mask β := fun y => key y = x

def keep (M : Rank β) (key : β → α) (S : Mask α) (x : α) (t : List α) :=
  let A := liftSet key (seen S t)
  M.r A < M.r (join A (bucket key x))

/-- The rank increment of a label is positive exactly when some
occurrence is not spanned. -/
theorem raises (M : Rank β) (ys : List β) (full : ∀ y, y ∈ ys)
    (A X : Mask β) :
    M.r A < M.r (join A X) ↔ ∃ y, X y ∧ M.r A < M.r (add y A) := by
  have h := total M A X ys
  rw [show pool A X ys = join A X by funext y; simp [pool,join,seen,full]] at h
  constructor
  · intro lt
    apply Classical.byContradiction
    intro no
    have none (t : List β) : tally (pick M A X) t = 0 := by
      induction t with
      | nil => rfl
      | cons y t ih =>
        have skip : ¬ pick M A X y t :=
          fun p => no ⟨y,p.1,Rank.smaller (fun _ a => Or.inl a) p.2⟩
        simp [tally,skip,ih]
    have := none ys
    omega
  · rintro ⟨y,hy,lt⟩
    have g := total M (add y A) X ys
    have e : pool (add y A) X ys = join A X := by
      funext z
      simp only [pool,add,seen,join,full,true_and]
      grind
    rw [e] at g
    omega

/-- Earlier occurrences of the same key may be in P. A true greedy
selection still forces the whole key to survive the filter. -/
theorem safe (M : Rank β) (ys : List β) (full : ∀ y, y ∈ ys)
    (key : β → α) (S : Mask α) (x : α) (t : List α)
    (y : β) (same : key y = x) (P : Mask β)
    (prior : ∀ z, key z ∈ t → P z)
    (win : M.r P < M.r (add y P)) : keep M key S x t := by
  exact (raises M ys full _ _).mpr
    ⟨y,same,Rank.smaller (fun z hz => prior z hz.1) win⟩

theorem sampledBound (M : Rank β) (ys : List β) (full : ∀ y, y ∈ ys) (key : β → α) (S : Mask α) (xs : List α) :
    tally (fun x t => S x ∧ keep M key S x t) xs ≤ M.r (liftSet key (seen S xs)) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x t ih =>
    rw [tally]
    by_cases hx : S x
    · have e : liftSet key (seen S (x::t)) =
          join (liftSet key (seen S t)) (bucket key x) := by
        funext z
        simp only [liftSet,seen,join,bucket,List.mem_cons]
        grind
      rw [e]
      simp only [hx,true_and,keep] at ih ⊢
      split
      · omega
      · have h := total M (liftSet key (seen S t)) (bucket key x) ys
        have eq (A X : Mask β) : pool A X ys = join A X := by
          funext y; simp [pool,join,seen,full]
        rw [eq] at h
        omega
    · have e : liftSet key (seen S (x::t)) = liftSet key (seen S t) := by
        funext z
        simp only [liftSet,seen,List.mem_cons]
        grind
      simp [hx,e,ih]

private theorem massBound (xs : List α) (f : Mask α → Nat) (r : Nat)
    (bound : ∀ S, f S ≤ r) : mass xs f ≤ 2^xs.length * r := by
  induction xs generalizing f with
  | nil => simpa [mass] using bound (fun _ => False)
  | cons x t ih =>
    have a := ih f bound
    have b := ih (fun S => f (SampleCut.flip x S)) (fun _ => bound _)
    simp only [mass,List.length_cons,Nat.pow_succ,Nat.mul_right_comm (2^t.length) 2 r]
    omega

/-- The expected number of retained labels is at most twice rank,
irrespective of the number of occurrences per label. -/
theorem survivors (M : Rank β) (ys : List β) (full : ∀ y, y ∈ ys)
    (key : β → α) (xs : List α) (covers : ∀ x, x ∈ xs) (nd : xs.Nodup) :
    mass xs (fun S => tally (keep M key S) xs) ≤ 2 * (2^xs.length * M.r allItems) := by
  have fair (S : Mask α) (x : α) (t : List α) (fresh : x ∉ t) :
      keep M key (SampleCut.flip x S) x t = keep M key S x t := by
    have a : seen (SampleCut.flip x S) t = seen S t := by
      funext y; by_cases h : y = x <;> simp [seen,SampleCut.flip,h,fresh]
    simp only [keep,a]
  rw [twice xs covers _ fair xs nd]
  apply Nat.mul_le_mul_left
  apply massBound
  intro S
  apply Nat.le_trans (sampledBound M ys full key S xs)
  have h := total M (liftSet key (seen S xs)) allItems ys
  have eq (A : Mask β) : pool A allItems ys = allItems := by
    funext y; simp [pool,seen,allItems,full]
  rw [eq] at h
  omega

/-- Expected child potential, with all quantities scaled by a common
denominator. Two rounds reduce rank to at most one quarter. -/
theorem budget (n r a first second : Nat)
    (shrink : 4*a ≤ r) (sample : 2*first ≤ n) (filtered : second ≤ 2*a) :
    4*((first+2*a) + (second+2*a)) ≤ 3*(n+2*r) := by omega

end
end LinearMatroid.LabelFilter
