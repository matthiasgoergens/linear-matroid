import LinearMatroid.SampleCut

/-! Fixed marks bound every test of an interval in PAIR_BUDGET.md. -/
namespace LinearMatroid.PairBudget
open Classical LocalOrder SampleCut
noncomputable section
variable {α β : Type}

def diff (M : Rank α) (A B : Mask α) (xs : List α) :=
  tally (fun x t => pick M A allItems x t ∧ ¬ pick M B allItems x t) xs

theorem count (M : Rank α) (F A B : Mask α) (fa : Sub F A) (fb : Sub F B)
    (xs : List α) :
    diff M A B xs + tally (pick M B allItems) xs ≤ tally (pick M F allItems) xs := by
  induction xs with
  | nil => simp [diff,tally]
  | cons x xs ih =>
    have incl {D : Mask α} (sub : Sub F D) (h : pick M D allItems x xs) :
        pick M F allItems x xs := ⟨h.1,Rank.smaller (fun b u => u.imp_left (sub b)) h.2⟩
    have := incl fa
    have := incl fb
    simp only [diff,tally] at *
    grind

theorem marks (M : Rank α) (F B : Mask α) (fb : Sub F B) (xs : List α) :
    diff M F B xs + tally (pick M B allItems) xs = tally (pick M F allItems) xs := by
  induction xs with
  | nil => simp [diff,tally]
  | cons x xs ih =>
    have incl (h : pick M B allItems x xs) :
        pick M F allItems x xs := ⟨h.1,Rank.smaller (fun b u => u.imp_left (fb b)) h.2⟩
    simp only [diff,tally] at *
    grind

/-- F contains the earlier prefix. A and B also include their respective
contracted exceptions. The bound uses the original order xs for all ys. -/
theorem test (M : Rank α) (F A B : Mask α) (fa : Sub F A) (fb : Sub F B)
    (xs ys : List α) (same : ∀ x, x ∈ xs ↔ x ∈ ys) :
    diff M A B ys ≤ diff M F B xs := by
  have eq (D : Mask α) : tally (pick M D allItems) xs = tally (pick M D allItems) ys := by
    have h := total M D allItems xs
    have g := total M D allItems ys
    rw [show pool D allItems xs = pool D allItems ys by funext x; simp [pool,seen,same]] at h
    omega
  have a := count M F A B fa fb ys
  have b := marks M F B fb xs
  rw [eq F,eq B] at b
  omega

def edge (u v : β) (S : Mask β) : Nat := if S u ∧ ¬ S v then 1 else 0

theorem quarter (cs : List β) (u v : β) (hu : u ∈ cs) (hv : v ∈ cs) (ne : u ≠ v) :
    mass cs (fun _ => 1) = 4 * mass cs (edge u v) := by
  let f := edge u v
  have e : (fun _ : Mask β => 1) = (fun S =>
      (f S + f (SampleCut.flip u S)) +
      (f (SampleCut.flip v S) + f (SampleCut.flip u (SampleCut.flip v S)))) := by
    funext S
    by_cases a : S u <;> by_cases b : S v <;>
      simp [f,edge,SampleCut.flip,a,b,ne,Ne.symm ne]
  rw [e,linear,linear,linear,symmetry cs u hu f,
    symmetry cs v hv (fun S => f (SampleCut.flip u S)), symmetry cs v hv f,
    symmetry cs u hu f]
  unfold f
  omega

inductive Charge : Nat → Nat → Prop
  | empty : Charge 0 0
  | split {l r a b c w} : Charge l a → Charge r b → 2*l ≤ w → 2*r ≤ w →
      l+r+1 = w → c ≤ 4*w → Charge w (a+b+c)

theorem levels {w n : Nat} (h : Charge w n) (d : Nat) (small : w < 2^d) :
    n ≤ 4*w*d := by
  induction h generalizing d with
  | empty => omega
  | @split l r a b c w _ _ hl hr sum cap il ir =>
    cases d with
    | zero => simp at small; omega
    | succ d =>
      rw [Nat.pow_succ] at small
      have left := il d (by omega)
      have right := ir d (by omega)
      have x := Nat.mul_le_mul_right d (show 4*l+4*r ≤ 4*w by omega)
      rw [Nat.add_mul] at x
      rw [Nat.mul_succ]
      omega

theorem budget {w n : Nat} (h : Charge w n) : n ≤ 4*w*(w.log2+1) :=
  levels h _ Nat.lt_log2_self

end
end LinearMatroid.PairBudget
