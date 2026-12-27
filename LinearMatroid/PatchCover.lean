import LinearMatroid.Freeze

/-! Overlapping local bounds on greedy decisions. See PATCH_COVER.md. -/
namespace LinearMatroid.PatchCover
open Classical LocalOrder Freeze
noncomputable section
variable {α : Type}

def cut (A S : Mask α) : Mask α := fun x => A x ∧ S x

def jump (M : Rank α) (x : α) (S : Mask α) := M.r S < M.r (add x S)

structure Bounds (M Q U : Rank α) (A : Mask α) : Prop where
  below : ∀ x, A x → ∀ S, jump Q x (cut A S) → jump M x S
  above : ∀ x, A x → ∀ S, jump M x S → jump U x (cut A S)

variable {M Q U : Rank α} {A : Mask α}

/-- C contracted, V live. Outside choices need never enter a patch solve. -/
theorem residual (b : Bounds M Q U A) (C V : Mask α) (x : α)
    (hx : A x) (t : List α) :
    (pick Q (cut A C) (cut A V) x t → pick M C V x t) ∧
    (pick M C V x t → pick U (cut A C) (cut A V) x t) := by
  have eq : pool (cut A C) (cut A V) t = cut A (pool C V t) := by
    funext y; simp only [pool,seen,cut]; grind
  unfold pick
  rw [eq]
  exact ⟨fun p => ⟨p.1.2,b.below x hx _ p.2⟩,
    fun p => ⟨⟨hx,p.1⟩,b.above x hx _ p.2⟩⟩

theorem gapMono (b : Bounds M Q U A) (xs : List α) (full : ∀ x, x ∈ xs)
    {S T : Mask α} (st : Sub S T) (ta : Sub T A) :
    Q.r T + U.r S ≤ U.r T + Q.r S := by
  have eq (t : List α) : cut A (pool S T t) = pool S T t := by
    funext y
    exact propext ⟨fun h => h.2,fun h =>
      ⟨ta y (h.elim (st y) (fun p => p.2)),h⟩⟩
  have le (t : List α) : tally (pick Q S T) t ≤ tally (pick U S T) t := by
    induction t with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have imp : pick Q S T x t → pick U S T x t := by
        intro p
        have h := ta x p.1
        have q := b.below x h (pool S T t)
        have u := b.above x h (pool S T t)
        rw [eq] at q u
        exact ⟨p.1,u (q p.2)⟩
      simp only [tally]
      split <;> split <;> first | omega | grind
  have q := total Q S T xs
  have u := total U S T xs
  have e : pool S T xs = T := by
    funext y; simp only [pool,seen,full,true_and]; exact propext (or_iff_right_of_imp (st y))
  rw [e] at q u
  have := le xs
  omega

theorem widthBound (b : Bounds M Q U A) (xs : List α) (full : ∀ x, x ∈ xs)
    (C V : Mask α) :
    let L := pick Q (cut A C) (cut A V)
    let H := pick U (cut A C) (cut A V)
    tally (fun x t => H x t ∧ ¬ L x t) xs + Q.r A ≤ U.r A := by
  let L := pick Q (cut A C) (cut A V)
  let H := pick U (cut A C) (cut A V)
  have count (ys : List α) :
      tally (fun x t => H x t ∧ ¬ L x t) ys + tally L ys = tally H ys := by
    induction ys with
    | nil => rfl
    | cons x t ih =>
      have imp : L x t → H x t := fun h =>
        let p := residual b C V x h.1.1 t
        p.2 (p.1 h)
      simp only [tally]
      by_cases h : L x t
      · simp [h,imp h]; omega
      · by_cases e : H x t <;> simp [h,e] <;> omega
  have a := gapMono b xs full (S := fun _ => False) (T := cut A C)
    (fun _ h => False.elim h) (fun _ h => h.1)
  rw [Q.zero,U.zero] at a
  have z := gapMono b xs full (S := pool (cut A C) (cut A V) xs) (T := A)
    (fun _ h => h.elim (fun p => p.1) (fun p => p.2.1)) (fun _ h => h)
  have q := total Q (cut A C) (cut A V) xs
  have u := total U (cut A C) (cut A V) xs
  have c := count xs
  unfold L H at c
  dsimp only
  omega

/-- A list with repetitions represents rational weights with common
denominator d. Missing coverage can be bought one unit at a time. -/
def hits (ps : List (Mask α × Nat)) (x : α) : Nat :=
  (ps.map (fun p => if p.1 x then 1 else 0)).sum

theorem incidence (xs : List α) (ps : List (Mask α × Nat)) :
    (xs.map (hits ps)).sum = (ps.map (fun p => sizeOfMask p.1 xs)).sum := by
  induction xs with
  | nil =>
    induction ps with
    | nil => rfl
    | cons p ps ih => simp only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,sizeOfMask,tally] at *; omega
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    clear ih
    induction ps with
    | nil => simp [hits]
    | cons p ps rec =>
      simp only [hits,List.map_cons,List.sum_cons,sizeOfMask,tally] at *
      omega

theorem fractional (xs : List α) (ps : List (Mask α × Nat)) (d : Nat)
    (stopped : ∀ p ∈ ps, sizeOfMask p.1 xs ≤ 2 * p.2) :
    d * xs.length ≤ 2 * (ps.map Prod.snd).sum +
      (xs.map (fun x => d - hits ps x)).sum := by
  have a : d * xs.length ≤ (xs.map (hits ps)).sum +
      (xs.map (fun x => d - hits ps x)).sum := by
    clear stopped
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one,List.map_cons,List.sum_cons]
      omega
  rw [incidence] at a
  have z : (ps.map (fun p => sizeOfMask p.1 xs)).sum ≤ 2 * (ps.map Prod.snd).sum := by
    clear a
    induction ps with
    | nil => simp
    | cons p ps ih =>
      obtain ⟨h,t⟩ := List.forall_mem_cons.mp stopped
      have := ih t
      simp only [List.map_cons,List.sum_cons]
      omega
  omega

/-- The per-stage bill counts label visits to pairs of solvers. -/
inductive Stage : Nat → Nat → Nat → Prop where
  | stop (n : Nat) : Stage n n 0
  | solve {n m k cost : Nat} (s gap : Nat) (cheap : 2 * gap ≤ s)
      (left : m + s ≤ n + gap) (tail : Stage m k cost) : Stage n k (s + cost)

theorem visits {n k cost : Nat} (h : Stage n k cost) : cost + 2 * k ≤ 2 * n := by
  induction h <;> omega

end
end LinearMatroid.PatchCover
