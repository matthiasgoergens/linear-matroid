import LinearMatroid.ProbePacking

/-! Dual lower bound for two opposite systems of slot probes.
Dual masses are lists with repetition and common denominator 2k. -/
namespace LinearMatroid.FractionalProbes
open Classical
variable {α : Type}

theorem splitSlot (a b : Nat → Nat) (m k : Nat)
    (cover : ∀ i, 1 ≤ i → i ≤ m → 2*k ≤ a i + b i) :
    ∃ u, u ≤ m ∧ (u < m → k ≤ a (u+1)) ∧ (0 < u → k ≤ b u) := by
  induction m with
  | zero => exact ⟨0,by omega,by omega,by omega⟩
  | succ m ih =>
    by_cases h : k ≤ b (m+1)
    · exact ⟨m+1,by omega,by omega,fun _ => h⟩
    obtain ⟨u,um,l,r⟩ := ih (fun i lo hi => cover i lo (by omega))
    have := cover (m+1) (by omega) (by omega)
    refine ⟨u,by omega,fun _ => ?_,r⟩
    by_cases g : u < m
    · exact l g
    · rw [show u = m by omega]; omega

theorem countHits {β : Type} (xs : List α) (ss : List β)
    (W : Mask α) (hit : β → α → Prop) (cost : β → Nat) (k : Nat)
    (many : ∀ x, W x → k ≤ sizeOfMask (fun s => hit s x) ss)
    (pack : ∀ s, sizeOfMask (fun x => W x ∧ hit s x) xs ≤ cost s) :
    k * sizeOfMask W xs ≤ (ss.map cost).sum := by
  let F := fun (ys : List α) s => sizeOfMask (fun x => W x ∧ hit s x) ys
  have rows (x : α) (ys : List α) (ts : List β) :
      (ts.map (F (x::ys))).sum = (ts.map (F ys)).sum +
        (if W x then sizeOfMask (fun s => hit s x) ts else 0) := by
    induction ts with
    | nil => simp [sizeOfMask,tally]
    | cons s t ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      unfold F sizeOfMask
      simp only [tally]
      grind
  have h (ys : List α) : k * sizeOfMask W ys ≤ (ss.map (F ys)).sum := by
    induction ys with
    | nil => simp [sizeOfMask,tally]
    | cons x t ih =>
      rw [rows]
      change k * ((if W x then 1 else 0) + sizeOfMask W t) ≤ _
      by_cases a : W x
      · have := many x a
        simp only [a,ite_true,Nat.mul_add,Nat.mul_one]; omega
      · simp [a,ih]
  apply Nat.le_trans (h xs)
  clear h many
  induction ss with
  | nil => exact Nat.le_refl _
  | cons s t ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (pack s) ih

/-- The synthetic witnesses are counted against every other scenario
which moves them in their favourable direction. -/
theorem dualGap (xs : List α) (m gap k : Nat) (L R : List (α → Nat))
    (f g : (α → Nat) → Nat) (W H : (α → Nat) → Mask α)
    (cover : ∀ x i, 1 ≤ i → i ≤ m →
      2*k ≤ sizeOfMask (fun s => s x < i) L + sizeOfMask (fun s => i ≤ s x) R)
    (width : ∀ u, (∀ x, u x ≤ m) → gap ≤ sizeOfMask (W u) xs + sizeOfMask (H u) xs)
    (early : ∀ u x, (∀ y, u y ≤ m) → W u x → u x < m)
    (late : ∀ u x, (∀ y, u y ≤ m) → H u x → 0 < u x)
    (left : ∀ u s, (∀ y, u y ≤ m) →
      sizeOfMask (fun x => W u x ∧ s x ≤ u x) xs ≤ f s)
    (right : ∀ u s, (∀ y, u y ≤ m) →
      sizeOfMask (fun x => H u x ∧ u x ≤ s x) xs ≤ g s) :
    k*gap ≤ (L.map f).sum + (R.map g).sum := by
  have ex (x : α) := splitSlot (fun i => sizeOfMask (fun s => s x < i) L)
    (fun i => sizeOfMask (fun s => i ≤ s x) R) m k (cover x)
  let u := fun x => choose (ex x)
  have spec (x : α) := choose_spec (ex x)
  have ok : ∀ x, u x ≤ m := fun x => (spec x).1
  have a := countHits xs L (W u) (fun s x => s x ≤ u x) f k (by
    intro x w
    simpa only [u,Nat.lt_succ_iff] using (spec x).2.1 (early u x ok w))
    (fun s => left u s ok)
  have b := countHits xs R (H u) (fun s x => u x ≤ s x) g k
    (fun x h => (spec x).2.2 (late u x ok h)) (fun s => right u s ok)
  have := Nat.mul_le_mul_left k (width u ok)
  rw [Nat.mul_add] at this
  omega

theorem dual (xs : List α) (m k : Nat) (L R : List (α → Nat))
    (f g : (α → Nat) → Nat) (W H : (α → Nat) → Mask α)
    (cover : ∀ x i, 1 ≤ i → i ≤ m →
      2*k ≤ sizeOfMask (fun s => s x < i) L + sizeOfMask (fun s => i ≤ s x) R)
    (width : ∀ u, (∀ x, u x ≤ m) → m ≤ sizeOfMask (W u) xs + sizeOfMask (H u) xs)
    (early : ∀ u x, (∀ y, u y ≤ m) → W u x → u x < m)
    (late : ∀ u x, (∀ y, u y ≤ m) → H u x → 0 < u x)
    (left : ∀ u s, (∀ y, u y ≤ m) →
      sizeOfMask (fun x => W u x ∧ s x ≤ u x) xs ≤ f s)
    (right : ∀ u s, (∀ y, u y ≤ m) →
      sizeOfMask (fun x => H u x ∧ u x ≤ s x) xs ≤ g s) :
    k*m ≤ (L.map f).sum + (R.map g).sum := by
  exact dualGap xs m m k L R f g W H cover width early late left right

end LinearMatroid.FractionalProbes

namespace LinearMatroid.FractionalProbes
open Classical
variable {α : Type}

/-- If C is a set of synthetic winners among outsiders, and every
member of C moves earlier, actual anchor winners and C are independent.
Use a full synthetic list (expensive first). The two predecessor
conditions express the slots of C and the unchanged anchor order. -/
theorem joint (M : Rank α) (xs : List α) (C Y : Mask α)
    (disj : ∀ x, C x → ¬ Y x)
    (win : ∀ x t, (∃ l, xs = l ++ x::t) → C x → takeItem M allItems x t)
    (actual : α → Mask α)
    (earlier : ∀ x t, (∃ l, xs = l ++ x::t) → Y x →
      Sub (seen (fun i => C i ∨ Y i) t) (actual x))
    (kept : ∀ x, Y x → M.r (actual x) < M.r (add x (actual x))) :
    sizeOfMask C xs + sizeOfMask Y xs ≤ M.r (seen (fun i => C i ∨ Y i) xs) := by
  rw [← greedy_rank]
  have go (ys : List α) (suf : ∃ l, xs = l ++ ys) :
      sizeOfMask C ys + sizeOfMask Y ys ≤ tally (takeItem M (fun i => C i ∨ Y i)) ys := by
    induction ys with
    | nil => simp [sizeOfMask,tally]
    | cons x t ih =>
      have c (h : C x) : takeItem M (fun i => C i ∨ Y i) x t :=
        restrict_take (fun _ _ => trivial) (Or.inl h) (win x t suf h)
      have y (h : Y x) : takeItem M (fun i => C i ∨ Y i) x t :=
        ⟨Or.inr h,Rank.smaller (earlier x t suf h) (kept x h)⟩
      obtain ⟨l,hl⟩ := suf
      specialize ih ⟨l ++ [x],by simp [hl]⟩
      have := disj x
      unfold sizeOfMask at *
      simp only [tally]
      grind
  exact go xs ⟨[],rfl⟩

/-- In the common slot order a winning anchor after contraction
already won without the contraction. The B losses in the larger
matroid count exactly its winning anchors. -/
theorem width (M : Rank α) (Z : Mask α) (P : α → Mask α) (anchors : List α)
    (m f g : Nat)
    (small : f + sizeOfMask (fun x => M.r (Freeze.join Z (P x)) <
      M.r (add x (Freeze.join Z (P x)))) anchors = m)
    (large : sizeOfMask (fun x => M.r (P x) < M.r (add x (P x))) anchors = g) :
    m ≤ f+g := by
  rw [← small,← large]
  apply Nat.add_le_add_left
  clear small large
  induction anchors with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have imp := Rank.smaller (M := M) (x := x) (A := P x) (B := Freeze.join Z (P x))
      (fun _ h => Or.inr h)
    unfold sizeOfMask at *
    simp only [tally]
    grind

end LinearMatroid.FractionalProbes

namespace LinearMatroid.FractionalProbes
open Freeze
variable {α : Type}

/-- P is the prefix before a bucket, X the bucket outsiders, Y its anchors.
Z is forced in for the early-anchor scan and absent for the late one. -/
structure Bucket (α : Type) where
  P : Mask α
  X : Mask α
  Y : Mask α

def gainY (M : Rank α) (P Y : Mask α) := M.r (join P Y) - M.r P

def first (M : Rank α) (Z : Mask α) (b : Bucket α) :=
  gainY M (join Z b.P) b.Y

def last (M : Rank α) (b : Bucket α) :=
  gainY M (join b.P b.X) b.Y

def loss (M : Rank α) (Z : Mask α) (b : Bucket α) :=
  first M Z b - gainY M (join (join Z b.P) b.X) b.Y

theorem bucketGap (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (Z : Mask α) (bs : List (Bucket α)) :
    (bs.map (first M Z)).sum ≤ (bs.map (last M)).sum + (bs.map (loss M Z)).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have h := dr M xs full (A := join b.P b.X) (B := join (join Z b.P) b.X)
      (fun _ u => Or.imp Or.inr id u) b.Y
    simp only [List.map_cons,List.sum_cons]
    have step : first M Z b ≤ last M b + loss M Z b := by
      unfold loss last gainY
      omega
    omega

theorem gapOfFewTies (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (Z : Mask α) (bs : List (Bucket α)) (f m t : Nat)
    (count : f + (bs.map (first M Z)).sum = m)
    (few : f < t → (bs.map (loss M Z)).sum + t ≤ m) :
    t ≤ f + (bs.map (last M)).sum := by
  have := bucketGap M xs full Z bs
  by_cases h : f < t
  · specialize few h
    omega
  · omega

end LinearMatroid.FractionalProbes
