import LinearMatroid.ScoreWindows

/-! Sensitivity of greedy on a block to a change of outside contractions. -/
namespace LinearMatroid.ContextTransfer
open Classical LocalOrder Freeze
noncomputable section
variable {α : Type}

def dist (P Q : α → List α → Prop) (xs : List α) :=
  tally (fun x t => ¬ (P x t ↔ Q x t)) xs

theorem triangle (P Q R : α → List α → Prop) (xs : List α) :
    dist P R xs ≤ dist P Q xs + dist Q R xs := by
  unfold dist
  induction xs with
  | nil => simp [tally]
  | cons x t ih => simp only [tally]; grind

theorem flip (M : Rank α) (C A : Mask α) (x : α) (xs : List α) :
    dist (pick M C A) (pick M (add x C) A) xs ≤ 1 := by
  have h : dist (pick M C A) (pick M (add x C) A) xs +
      tally (pick M (add x C) A) xs = tally (pick M C A) xs := by
    unfold dist
    induction xs with
    | nil => rfl
    | cons y t ih =>
      have imp : pick M (add x C) A y t → pick M C A y t :=
        fun p => ⟨p.1, Rank.smaller (fun z u => Or.imp_left Or.inr u) p.2⟩
      simp only [tally]; grind
  have := (ScoreWindows.fix_one M C A x xs).2
  omega

theorem symmetric (P Q : α → List α → Prop) (xs : List α) :
    dist P Q xs = dist Q P xs := by
  unfold dist
  congr 1
  funext x t
  exact propext (not_congr iff_comm)

def load (C : Mask α) : List α → Mask α
  | [] => C
  | x::xs => add x (load C xs)

theorem extend (M : Rank α) (C A : Mask α) (xs ys : List α) :
    dist (pick M C A) (pick M (load C ys) A) xs ≤ ys.length := by
  induction ys with
  | nil => simp [load,dist, show ∀ (ts : List α), tally (fun _ _ => False) ts = 0 by
      intro ts; induction ts <;> simp_all [tally]]
  | cons y t ih =>
    exact Nat.le_trans (triangle _ (pick M (load C t) A) _ _)
      (Nat.add_le_add ih (flip M _ A y xs))

/-- C is the common part of two contraction sets. Lists u,v enumerate
the two differences. The scan order is entirely arbitrary. -/
theorem transfer (M : Rank α) (C A : Mask α) (xs u v : List α) :
    dist (pick M (load C u) A) (pick M (load C v) A) xs ≤ u.length + v.length := by
  apply Nat.le_trans (triangle _ (pick M C A) _ _)
  rw [symmetric _ (pick M C A)]
  exact Nat.add_le_add (extend M C A xs u) (extend M C A xs v)

end
end LinearMatroid.ContextTransfer
