import LinearMatroid.ReleaseTail

/-! Failed self-nominations form a stable observation of the sample. -/
namespace LinearMatroid.ReleaseCube
open Classical ReleaseTail
noncomputable section
variable {α : Type}

-- P i is the cheaper prefix before i. The test releases i even if absent.
def pre (B : Mask α) (P : α → Mask α) (S : Mask α) (i : α) : Mask α :=
  fun x => P i x ∨ (B x ∧ ¬ S x ∧ x ≠ i)

def missed (M : Rank α) (B : Mask α) (P : α → Mask α) (S : Mask α) : Mask α :=
  fun i => ¬ M.r (pre B P S i) < M.r (add i (pre B P S i))

theorem stable (M : Rank α) (B : Mask α) (P : α → Mask α)
    (order : ∀ i j, i ≠ j → ¬ P j i → P i j ∧ Sub (P j) (P i))
    (S : Mask α) (i : α) (good : ¬ missed M B P S i) :
    missed M B P (add i S) = missed M B P S := by
  funext j
  unfold missed at *
  by_cases eq : pre B P S j = pre B P (add i S) j
  · rw [eq]
  have h : i ≠ j ∧ B i ∧ ¬ S i ∧ ¬ P j i := by
    apply Classical.byContradiction
    intro bad
    apply eq
    funext x
    unfold pre add
    grind
  obtain ⟨before,sub⟩ := order i j h.1 h.2.2.2
  let A := pre B P (add i S) j
  have old : pre B P S j = add i A := by
    funext x
    unfold A pre add
    grind
  have inc : Sub (add j A) (pre B P S i) := by
    intro x hx
    rcases hx with e | hx
    · exact Or.inl (e.symm ▸ before)
    rcases hx with u | ⟨b,t,_⟩
    · exact Or.inl (sub x u)
    · exact Or.inr ⟨b,fun s => t (Or.inr s),fun e => t (Or.inl e)⟩
  have fresh := Rank.smaller inc (Classical.not_not.mp good)
  have orig := Rank.smaller (A := A) (fun _ u => Or.inr u) fresh
  have swap : add j (add i A) = add i (add j A) := by
    funext x; simp [add, or_left_comm]
  rw [old,swap]
  change (¬ M.r A < M.r (add j A)) = _
  have := M.step i A
  have := M.step i (add j A)
  apply propext
  omega

-- Products along the sampling tree. The payoff sees only the final miss set.
def tilted (p u v : Rat) (Z : Mask α → Mask α) :
    List α → Mask α → (Mask α → Rat) → Rat
  | [], S, f => f (Z S)
  | i::xs, S, f =>
    avg p (tilted p u v Z xs S (fun z => if z i then u*f z else f z))
      (tilted p u v Z xs (add i S) (fun z => if z i then v*f z else f z))

theorem merge (p q u v : Rat) (no : (1-p)*u = 1-q) (yes : p*v = q)
    (Z : Mask α → Mask α) (stableZ : ∀ S i, ¬ Z S i → Z (add i S) = Z S)
    (own : ∀ S i, Z (add i S) i = Z S i) (i : α) (xs : List α) (S : Mask α) (f : Mask α → Rat) :
    avg p (mean q (fun T => if Z T i then u*f (Z T) else f (Z T)) xs S)
      (mean q (fun T => if Z T i then v*f (Z T) else f (Z T)) xs (add i S)) =
    avg q (mean q (fun T => f (Z T)) xs S)
      (mean q (fun T => f (Z T)) xs (add i S)) := by
  induction xs generalizing S with
  | nil =>
    simp only [mean]
    by_cases h : Z S i
    · have h' : Z (add i S) i := (own S i).symm ▸ h
      simp only [h,h',ite_true,avg,← Rat.mul_assoc,no,yes]
    · rw [stableZ S i h]
      simp only [h,ite_false,avg]
      grind
  | cons j xs ih =>
    have a := ih S
    have b := ih (add j S)
    have swap : add j (add i S) = add i (add j S) := by
      funext x; simp [add, or_left_comm]
    simp only [mean,swap]
    have mix (a b c d : Rat) : avg p (avg q a b) (avg q c d) =
        avg q (avg p a c) (avg p b d) := by unfold avg; grind
    rw [mix,a,b]
    unfold avg
    grind

theorem changeRate (p q u v : Rat) (no : (1-p)*u = 1-q) (yes : p*v = q)
    (M : Rank α) (B : Mask α) (P : α → Mask α)
    (order : ∀ i j, i ≠ j → ¬ P j i → P i j ∧ Sub (P j) (P i))
    (xs : List α) (S : Mask α) (f : Mask α → Rat) :
    tilted p u v (missed M B P) xs S f =
      mean q (fun T => f (missed M B P T)) xs S := by
  have own (T : Mask α) (i : α) : missed M B P (add i T) i = missed M B P T i := by
    have e : pre B P (add i T) i = pre B P T i := by
      funext x
      unfold pre add
      grind
    unfold missed
    rw [e]
  induction xs generalizing S f with
  | nil => rfl
  | cons i xs ih =>
    rw [tilted,ih,ih,mean]
    exact merge p q u v no yes _ (stable M B P order) own i xs S f

theorem normalised (p q u v : Rat) (no : (1-p)*u = 1-q) (yes : p*v = q)
    (M : Rank α) (B : Mask α) (P : α → Mask α)
    (order : ∀ i j, i ≠ j → ¬ P j i → P i j ∧ Sub (P j) (P i))
    (xs : List α) (S : Mask α) :
    tilted p u v (missed M B P) xs S (fun _ => 1) = 1 := by
  rw [changeRate p q u v no yes M B P order]
  change mean q (fun _ => 1) xs S = 1
  induction xs generalizing S with
  | nil => rfl
  | cons i xs ih =>
    rw [mean, ih, ih]
    unfold avg
    grind

end
end LinearMatroid.ReleaseCube
