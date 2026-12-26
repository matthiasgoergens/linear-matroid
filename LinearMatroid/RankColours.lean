import LinearMatroid.BlockPrediction

/-! Two colours turn prediction errors into rank discrepancies.
Each opening (A,B) makes B available once A is in the real prefix.
U,V record the whole opened groups, W records all prerequisites. -/
namespace LinearMatroid.RankColours
open Freeze LocalOrder
variable {α : Type}

inductive Paint : List (Mask α × Mask α) → Mask α → Mask α → Mask α → Prop where
  | empty : Paint [] (fun _ => False) (fun _ => False) (fun _ => False)
  | left {l U V W} (A B : Mask α) : Paint l U V W →
      Paint ((A,B)::l) (join (join U A) B) V (join W A)
  | swap {l U V W} : Paint l U V W → Paint l V U W

inductive Bill (M : Rank α) : List (Mask α × Mask α) → Mask α → Nat → Prop where
  | empty : Bill M [] (fun _ => False) 0
  | step {l D k} (A B : Mask α) : Bill M l D k →
      Bill M ((A,B)::l) (join (join D A) B) (k + gain M D A B)

theorem monotone (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    {U V : Mask α} (s : Sub U V) : M.r U ≤ M.r V := by
  have t := total M U V xs
  rw [show pool U V xs = V by
    funext y; simp only [pool,seen,full,true_and]; exact propext (or_iff_right_of_imp (s y))] at t
  omega

theorem grow (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (U V W D A B : Mask α) (sub : Sub U D)
    (best : M.r (join V A) + M.r U ≤ M.r (join U A) + M.r V) :
    let L := join (join U A) B
    let Z := join W A
    gain M D A B + M.r (join L Z) + M.r (join V Z) + 2 * M.r U ≤
      2 * M.r L + M.r (join U W) + M.r (join V W) := by
  dsimp only
  have b := dr M xs full (A := join U A) (B := join D A)
    (fun x a => a.imp_left (sub x)) B
  have u := dr M xs full (A := U) (B := join U W) (fun _ e => .inl e) (join A B)
  have v := dr M xs full (A := V) (B := join V W) (fun _ e => .inl e) A
  rw [show join (join U W) (join A B) = join (join (join U A) B) (join W A) by
        funext x; simp only [join]; grind,
      show join U (join A B) = join (join U A) B by funext x; simp [join,or_assoc]] at u
  rw [show join (join V W) A = join V (join W A) by funext x; simp [join,or_assoc]] at v
  have := monotone M xs full (U := join D A) (V := join (join D A) B) (fun _ e => .inl e)
  unfold gain
  omega

theorem colour (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    {l D k} (h : Bill M l D k) :
    ∃ U V W, Paint l U V W ∧ Sub U D ∧ Sub V D ∧
      k + M.r (join U W) + M.r (join V W) ≤ 2 * (M.r U + M.r V) := by
  induction h with
  | empty =>
    refine ⟨_,_,_,.empty,fun _ a => a,fun _ a => a,?_⟩
    rw [show join (fun _ : α => False) (fun _ => False) = (fun _ => False) by
      funext x; simp [join], M.zero]; omega
  | @step l D k A B _ ih =>
    obtain ⟨U,V,W,p,s,t,r⟩ := ih
    have addLeft (X Y : Mask α) (a : Paint l X Y W) (i : Sub X D) (j : Sub Y D)
        (prev : k + M.r (join X W) + M.r (join Y W) ≤ 2 * (M.r X + M.r Y))
        (best : M.r (join Y A) + M.r X ≤ M.r (join X A) + M.r Y) :
        ∃ U V W, Paint ((A,B)::l) U V W ∧ Sub U (join (join D A) B) ∧
          Sub V (join (join D A) B) ∧
          k + gain M D A B + M.r (join U W) + M.r (join V W) ≤ 2 * (M.r U + M.r V) := by
      refine ⟨_,_,_,.left A B a,fun x e => e.imp_left (Or.imp_left (i x)),
        fun x e => .inl (.inl (j x e)),?_⟩
      have := grow M xs full X Y W D A B i best
      dsimp only at this
      omega
    by_cases b : M.r (join V A) + M.r U ≤ M.r (join U A) + M.r V
    · exact addLeft U V p s t r b
    · exact addLeft V U (.swap p) t s (by omega) (by omega)

theorem discrepancy (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    {l D k} {q e f : Nat} (h : Bill M l D k)
    (test : ∀ U V W, Paint l U V W → M.r U + M.r V ≤ q + 2*e ∧ q ≤ M.r W + f) :
    k ≤ 4*e + 2*f := by
  obtain ⟨U,V,W,p,_,_,r⟩ := colour M xs full h
  have a := monotone M xs full (U := W) (V := join U W) (fun _ u => .inr u)
  have b := monotone M xs full (U := W) (V := join V W) (fun _ u => .inr u)
  obtain ⟨c,d⟩ := test U V W p
  omega

end LinearMatroid.RankColours
