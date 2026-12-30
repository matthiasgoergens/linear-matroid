import LinearMatroid.GapFlags

/-! A public hierarchy of parallel classes along an increasing row
prefix. One colour guess turns a successful threshold into a usable
surrogate, with no price requirement on the surrogate itself. -/
namespace LinearMatroid.ClassScale
open LocalTimes Freeze
variable {α : Type} {M : Rank α}

def cluster (M : Rank α) (P C : Mask α) (x : α) : Mask α :=
  fun y => C y ∧ spans M (add x P) y

/-- Substitution inside a later cluster. -/
theorem nested (xs : List α) (full : ∀ x, x ∈ xs)
    {P Q C : Mask α} {j y : α} (le : Sub P Q) (same : spans M (add y Q) j) :
    Sub (cluster M P C j) (cluster M Q C y) := by
  intro z hz
  refine ⟨hz.1, through xs full hz.2 ?_⟩
  rintro x (rfl|e)
  · exact same
  exact TreeSpans.flat xs full (fun _ a => a) (Or.inr (le x e)) rfl

/-- j is the earliest member, y any member passing its threshold.
The prefix at y separates the still unarrived winning rows. -/
theorem contain (xs : List α) (full : ∀ x, x ∈ xs)
    {P Q R W C : Mask α} {j y : α}
    (pq : Sub P Q) (qr : Sub Q R) (qw : Sub Q W)
    (parallel : spans M (add y W) j)
    (sep : M.r (add j (add y Q)) + M.r W ≤
      M.r (join (add j (add y Q)) W) + M.r Q) :
    Sub (cluster M P C j) (cluster M R C y) := by
  have e : join (add y Q) W = add y W := by
    funext z
    apply propext
    specialize qw z
    unfold join add
    grind
  have h := (ProjectionLift.lift M xs full W Q (add j (add y Q)) qw sep
    (add y Q) (fun _ a => Or.inr a) (fun _ a => Or.inr a) j (Or.inl rfl))
  rw [e] at h
  exact nested xs full (fun z a => qr z (pq z a))
    (fun g => parallel (h.mpr (Rank.smaller (fun z a => a.imp_right (qr z)) g)))

/-- A monochromatic chain points to a common leaf. The predicted
colour is that of the earliest member's actual cluster. -/
theorem surrogate {P C U : Mask α} {j : α}
    (live : ∀ x, C x → ¬ spans M P x) (inc : Sub (cluster M P C j) U)
    (colour : Mask α → Nat) (leaf : Mask α → α)
    (low : colour U ≤ colour (cluster M P C j))
    (mono : colour (cluster M P C j) ≤ colour U)
    (chain : Sub (cluster M P C j) U → colour (cluster M P C j) = colour U →
      cluster M P C j (leaf U)) :
    spans M (add (leaf U) P) j := by
  have eq := Nat.le_antisymm mono low
  have mem := (chain inc eq).2
  have nonloop := live _ (chain inc eq).1
  exact PathFilter.exchange nonloop mem

/-- A merge tree. A node of higher arity can fold its children in
decreasing colour order, obtaining exactly the same Strahler number. -/
inductive Merge (α : Type) where
  | tip (x : α)
  | fork (a b : Merge α)

namespace Merge

def leaves : Merge α → Nat
  | tip _ => 1
  | fork a b => leaves a + leaves b

def level : Merge α → Nat
  | tip _ => 0
  | fork a b => if level a = level b then level a + 1 else max (level a) (level b)

def point : Merge α → α
  | tip x => x
  | fork a b => if level a < level b then point b else point a

inductive Below : Merge α → Merge α → Prop
  | self (a) : Below a a
  | left {x a} (b) : Below x a → Below x (fork a b)
  | right {x b} (a) : Below x b → Below x (fork a b)

theorem bound (a : Merge α) : 2^a.level ≤ a.leaves := by
  induction a with
  | tip => exact Nat.le_refl _
  | fork a b ha hb =>
    rw [leaves, level]
    split
    · rename_i h
      rw [h, Nat.pow_succ]
      rw [h] at ha
      omega
    · rcases Nat.le_total a.level b.level with l|l
      · rw [Nat.max_eq_right l]; omega
      · rw [Nat.max_eq_left l]; omega

theorem pointer {x a : Merge α} (sub : Below x a) :
    x.level ≤ a.level ∧ (x.level = a.level → x.point = a.point) := by
  induction sub with
  | self => exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | left b _ ih =>
    rw [level, point]
    split <;> split <;> grind
  | right a _ ih =>
    rw [level, point]
    split <;> split <;> grind

end Merge
end LinearMatroid.ClassScale
