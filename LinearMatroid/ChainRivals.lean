import LinearMatroid.LaminarScreen
import LinearMatroid.InversionMatch

/-! After contracting common winners and deleting common losers, the
two answer masks are complementary. Splice through any third order. -/
namespace LinearMatroid.ChainRivals
open InversionMatch Classical
variable {α : Type} {M : Rank α} {u v w : Order α} {x y : α}

def edge (M : Rank α) (u v w : Order α) (x y : α) :=
  paired M u w x y ∨ paired M w v x y

theorem flip (e : edge M u v w x y) : edge M v u w y x :=
  e.elim (fun p => .inr (reversePair p)) (fun p => .inl (reversePair p))

theorem ends (comp : ∀ a, win M v a ↔ ¬win M u a)
    (e : edge M u v w x y) : win M u x ∧ win M v y := by
  rcases e with a|a
  · exact ⟨a.1.1,(comp y).mpr a.2.1.2⟩
  exact ⟨byContradiction (fun n => a.1.2 ((comp x).mpr n)), a.2.1.1⟩

theorem perfect (comp : ∀ a, win M v a ↔ ¬win M u a)
    (w : Order α) (a : win M u x) :
    ∃ y, edge M u v w x y ∧ ∀ z, edge M u v w x z → y = z := by
  by_cases b : win M w x
  · obtain ⟨y,p,h⟩ := matching b (show ¬win M v x from fun e => (comp x).mp e a)
    exact ⟨y,.inr p,fun z e => h z (e.resolve_left fun q => q.1.2 b)⟩
  obtain ⟨y,p,h⟩ := matching a b
  exact ⟨y,.inl p,fun z e => h z (e.resolve_right fun q => b.elim q.1.1)⟩

theorem unknown {P : α → α → Prop}
    (ok : ∀ a b, P a b → u.pos a < u.pos b ∧ v.pos a < v.pos b ∧ w.pos a < w.pos b)
    (e : edge M u v w x y) : ¬P x y ∧ ¬P y x := by
  have a := ok x y
  have b := ok y x
  rcases e with e|e <;> have := inversion e <;> grind

theorem reversed (ok : ∀ a b, u.pos a < u.pos b → v.pos a < v.pos b → w.pos a < w.pos b)
    (e : edge M u v w x y) : u.pos x < u.pos y ∧ v.pos y < v.pos x := by
  have a := ok x y
  have b := ok y x
  have ne : x ≠ y := by rcases e with p|p <;> have := inversion p <;> grind
  have hu : u.pos x ≠ u.pos y := fun h => ne (u.inj h)
  have hv : v.pos x ≠ v.pos y := fun h => ne (v.inj h)
  rcases e with e|e <;> have := inversion e <;> omega

noncomputable def bit (p : Prop) : Nat := if p then 1 else 0

/-- Each split spends one unit of the intermediate basis surplus.
The sum telescopes by counting the endpoints of the matching. -/
theorem cut (A : Mask α) (initial : ∀ a b, w.pos a < w.pos b → A b → A a)
    (e : edge M u v w x y) :
    bit (¬(A x ↔ A y)) + bit (A x) + bit (A y) =
      2 * (bit (A x ∧ win M w x) + bit (A y ∧ win M w y)) := by
  have a := initial x y
  have b := initial y x
  unfold bit
  rcases e with e|e <;> have := inversion e <;> unfold paired at e <;> grind

end LinearMatroid.ChainRivals

namespace LinearMatroid.ChainRivals
open Classical Freeze LaminarScreen LocalOrder
noncomputable section
variable {α : Type} (M : Rank α) (B : Mask α) (c h : α → Nat)

def rows (k j : Nat) : Mask α := fun x =>
  B x ∧ (k ≤ h x ∨ c x + k ≤ h x + j)

def layer (j : Nat) : Mask α := fun x => j < c x

/-- A surviving high column loses its marginal in some layer.
Support rows either precede the column and dominate its score,
or satisfy the assignment dual constraint. -/
theorem pivot (k : Nat) (y : α) (t : List α) (S : Mask α)
    (span : M.r (add y S) ≤ M.r S)
    (support : ∀ x, S x → B x ∧
      ((x ∈ t ∧ c y ≤ c x) ∨ h y ≤ h x + (c y - c x)))
    (hi : k ≤ h y) (w : pick M (rows B c h k 0) allItems y t) :
    ∃ j, j < c y ∧ pick M (rows B c h k j) (layer c j) y t ∧
      ¬pick M (rows B c h k (j+1)) (layer c j) y t := by
  let alive := fun j => M.r (pool (rows B c h k j) (layer c j) t) <
    M.r (add y (pool (rows B c h k j) (layer c j) t))
  apply Classical.byContradiction; intro bad
  have start : alive 0 := Rank.smaller (fun _ v => v.imp_right
    (fun a => ⟨a.1,trivial⟩)) w.2
  have keep (j : Nat) (lt : j < c y) (a : alive j) :
      pick M (rows B c h k (j+1)) (layer c j) y t := by
    apply Classical.byContradiction; intro b
    exact bad ⟨j,lt,⟨lt,a⟩,b⟩
  have live (j : Nat) (le : j ≤ c y) : alive j := by
    induction j with
    | zero => exact start
    | succ j ih =>
      have u := keep j le (ih (by omega))
      exact Rank.smaller (fun _ v => v.imp_right
        (fun b => ⟨b.1,Nat.lt_of_succ_lt b.2⟩)) u.2
  apply Nat.not_lt_of_ge span
  cases e : c y with
  | zero =>
    apply Rank.smaller _ w.2
    intro x a
    obtain ⟨b,p⟩ := support x a
    rcases p with ⟨m,p⟩|p
    · exact .inr ⟨by assumption,trivial⟩
    exact .inl ⟨b,.inl (by omega)⟩
  | succ j =>
    have a := keep j (by omega) (live j (by omega))
    apply Rank.smaller _ a.2
    intro x u
    obtain ⟨b,p⟩ := support x u
    rcases p with ⟨m,p⟩|p
    · exact .inr ⟨by assumption,show j < c x by omega⟩
    exact .inl ⟨b,by omega⟩

def gap (A L : Mask α) := M.r (join L A) - M.r (join L (fun x => B x ∧ A x))

variable (xs : List α) (full : ∀ x, x ∈ xs)
include full

theorem cell (A L R T : Mask α) (lr : Sub L R) (rt : Sub R T)
    (indep : M.r (join R (fun x => B x ∧ A x)) + M.r L =
      M.r (join L (fun x => B x ∧ A x)) + M.r R) :
    tally (fun y t => pick M L A y t ∧ ¬pick M R A y t) xs + gap M B A T ≤
      gap M B A L := by
  let C := fun x => B x ∧ A x
  have eq (W : Mask α) : M.r W + tally (pick M W A) xs = M.r (join W A) := by
    rw [total,show pool W A xs = join W A by funext x; simp [pool,join,seen,full]]
  have count (ys : List α) :
      tally (fun y t => pick M L A y t ∧ ¬pick M R A y t) ys +
      tally (pick M R A) ys = tally (pick M L A) ys := by
    induction ys with
    | nil => rfl
    | cons y t ih =>
      have imp (a : pick M R A y t) : pick M L A y t :=
        ⟨a.1,Rank.smaller (fun z p => p.imp_left (lr z)) a.2⟩
      simp only [tally]
      grind
  have m := dr M xs full (show Sub (join R C) (join T C)
    from fun x p => p.imp_left (rt x)) A
  have clean (W : Mask α) : join (join W C) A = join W A := by
    funext x; simp [C,join]; grind
  rw [clean,clean] at m
  have low := rankMono M xs full (show Sub (join T C) (join T A)
    from fun _ p => p.imp_right And.right)
  have := count xs
  have := eq L
  have := eq R
  unfold gap
  unfold C at m low
  omega

def pot (k : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => pot k j + gap M B (layer c j) (rows B c h k j)

def hit (k j : Nat) (y : α) (t : List α) :=
  pick M (rows B c h k j) (layer c j) y t ∧
  ¬pick M (rows B c h k (j+1)) (layer c j) y t

theorem charge (ind : ∀ S, Sub S B → M.r S = sizeOfMask S xs) (k j : Nat) :
    tally (hit M B c h (k+1) j) xs +
      gap M B (layer c j) (rows B c h k j) ≤
      gap M B (layer c j) (rows B c h (k+1) j) := by
  apply cell M B xs full
  · intro x p; unfold rows at *; exact ⟨p.1,by omega⟩
  · intro x p; unfold rows at *; exact ⟨p.1,by omega⟩
  rw [ind _ (by simp only [Sub,join,rows]; grind),ind _ (fun _ p => p.1),
      ind _ (by simp only [Sub,join,rows]; grind),ind _ (fun _ p => p.1)]
  clear full ind
  induction xs with
  | nil => rfl
  | cons x t ih =>
    simp only [sizeOfMask,tally,join,rows,layer] at *
    grind

theorem horizontal (ind : ∀ S, Sub S B → M.r S = sizeOfMask S xs)
    (k n : Nat) :
    tally (fun y t => ∃ j, j < n ∧ hit M B c h (k+1) j y t) xs +
      pot M B c h k n ≤ pot M B c h (k+1) n := by
  induction n with
  | zero =>
    simp only [pot,Nat.not_lt_zero,false_and,exists_false]
    clear full ind
    induction xs <;> simp_all [tally]
  | succ n ih =>
    have a := charge M B c h xs full ind k n
    let P := fun s y t => ∃ j, j < s ∧ hit M B c h (k+1) j y t
    have u (ys : List α) : tally (P (n+1)) ys ≤
        tally (P n) ys + tally (hit M B c h (k+1) n) ys := by
      induction ys with
      | nil => exact Nat.le_refl _
      | cons y t ht =>
        have d (p : P (n+1) y t) : P n y t ∨ hit M B c h (k+1) n y t := by
          obtain ⟨j,l,b⟩ := p
          by_cases e : j = n
          · exact .inr (e ▸ b)
          exact .inl ⟨j,by omega,b⟩
        simp only [tally]; split <;> split <;> split <;> first | omega | solve_by_elim | grind +verbose
    specialize u xs
    unfold P at u
    rw [pot,pot]
    omega

/-- One horizontal strip of the assignment dual bound. Columns must
win in the second scan. Their row supports are supplied explicitly. -/
theorem level (ind : ∀ S, Sub S B → M.r S = sizeOfMask S xs)
    (k n : Nat) (cap : ∀ y, c y ≤ n)
    (cols : ∀ y t, (∃ a, xs = a ++ y::t) → ¬B y →
      takeItem M allItems y t ∧ ∃ S, M.r (add y S) ≤ M.r S ∧
      ∀ x, S x → B x ∧ ((x ∈ t ∧ c y ≤ c x) ∨ h y ≤ h x + (c y - c x))) :
    sizeOfMask (fun y => ¬B y ∧ k+1 ≤ h y) xs + pot M B c h k n ≤
      sizeOfMask (fun y => B y ∧ k+1 ≤ h y) xs + pot M B c h (k+1) n := by
  let Y := fun y => ¬B y ∧ k+1 ≤ h y
  let H := rows B c h (k+1) 0
  let P := fun y t => ∃ j, j < n ∧ hit M B c h (k+1) j y t
  have cnt (ys : List α) (tail : ∃ a, xs = a ++ ys) :
      sizeOfMask Y ys + tally (pick M H allItems) ys ≤
        tally (takeItem M allItems) ys + tally P ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons y t ih =>
      obtain ⟨a,e⟩ := tail
      specialize ih ⟨a++[y],by simp [e]⟩
      have w (p : pick M H allItems y t) : takeItem M allItems y t :=
        ⟨trivial,Rank.smaller (fun _ v => Or.inr v) p.2⟩
      have z (b : Y y) := cols y t ⟨a,e⟩ b.1
      have hp (b : Y y) (p : pick M H allItems y t) : P y t := by
        obtain ⟨_,S,s,g⟩ := z b
        obtain ⟨j,l,q⟩ := pivot M B c h (k+1) y t S s g b.2 p
        exact ⟨j,Nat.lt_of_lt_of_le l (cap y),q⟩
      simp only [sizeOfMask,tally] at ih ⊢
      grind
  have a := cnt xs ⟨[],rfl⟩
  have eq := total M H allItems xs
  rw [show pool H allItems xs = seen allItems xs by funext x; simp [pool,seen,full,allItems],
      ← greedy_rank,ind H (fun _ v => v.1)] at eq
  have e : H = (fun y => B y ∧ k+1 ≤ h y) := by
    funext y; simp only [H,rows]; grind
  rw [e] at eq a
  have z := horizontal M B c h xs full ind k n
  unfold P Y at a
  omega

def mass (A : Mask α) (xs : List α) : Nat → Nat
  | 0 => 0
  | k+1 => mass A xs k + sizeOfMask (fun x => A x ∧ k+1 ≤ h x) xs

def slack : Nat → Nat
  | 0 => 0
  | j+1 => slack j + (M.r (layer c j) - M.r (fun x => B x ∧ layer c j x))

/-- Sum the integer dual levels. At a cap above both arrays the
two masses are the sums of the vertex heights on the two shores. -/
theorem weighted (ind : ∀ S, Sub S B → M.r S = sizeOfMask S xs)
    (n : Nat) (cap : ∀ y, c y ≤ n)
    (cols : ∀ y t, (∃ a, xs = a ++ y::t) → ¬B y →
      takeItem M allItems y t ∧ ∃ S, M.r (add y S) ≤ M.r S ∧
      ∀ x, S x → B x ∧ ((x ∈ t ∧ c y ≤ c x) ∨ h y ≤ h x + (c y - c x)))
    (m : Nat) :
    mass h (fun y => ¬B y) xs m ≤ mass h B xs m + slack M B c n := by
  have s (k : Nat) : mass h (fun y => ¬B y) xs k ≤
      mass h B xs k + pot M B c h k n := by
    induction k with
    | zero => simp [mass]
    | succ k ih =>
      have := level M B c h xs full ind k n cap cols
      rw [mass,mass]
      omega
  apply Nat.le_trans (s m)
  apply Nat.add_le_add_left
  clear cols cap s
  induction n with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [pot,slack]
    apply Nat.add_le_add ih
    let A := layer c j
    let C := fun x => B x ∧ A x
    let L := rows B c h m j
    have g := dr M xs full (show Sub C (join L C) from fun _ v => .inr v) A
    rw [show join C A = A by funext x; simp [C,join],
        show join (join L C) A = join L A by funext x; simp [C,join]; grind] at g
    change M.r (join L A) - M.r (join L C) ≤ M.r A - M.r C
    omega
end
end LinearMatroid.ChainRivals
