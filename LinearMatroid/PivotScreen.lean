import LinearMatroid.HiddenFrame
import LinearMatroid.ChangedPivots

/-! Projecting a set of paired witnesses past the missing basis coordinates. -/
namespace LinearMatroid.PivotScreen
open HiddenFrame ChangedPivots
open Classical
variable {α : Type} {M : Rank α} {C P : Mask α} {x : α}

/-- Adding elements spanned by the starting set cannot consume
an independent coordinate. -/
theorem stillFresh (s : List α) (fresh : ¬ Sp M C x)
    (inside : ∀ z ∈ s, Sp M C z) : ¬ Sp M (joinList C s) x := by
  have a := noGain M C s inside
  have b := noGain M (add x C) s (fun z hz =>
    up (inside z hz) (fun _ h => .inr h))
  rw [show joinList (add x C) s = add x (joinList C s) by
    funext i; simp [add,joinList,or_assoc]] at b
  unfold Sp at *
  omega

/-- C comprises the whole public basis and all earlier hidden
coordinates. P comprises just the earlier public basis elements
and earlier hidden coordinates. s is the earlier witness list.
No remaining coordinate from h can spoil the rank gain of x. -/
theorem screen (s h : List α) (sub : Sub P C)
    (inside : ∀ z ∈ s, Sp M C z) (localSpan : Sp M C x)
    (free : ¬ Sp M (joinList P s) x)
    (ind : ∀ b ∈ h, ¬ Sp M (joinList C (h.eraseP (fun t => decide (t = b)))) b)
    (nd : h.Nodup) :
    ¬ Sp M (joinList (joinList P s) h) x := by
  induction h with
  | nil =>
    rw [show joinList (joinList P s) [] = joinList P s by funext i; simp [joinList]]
    exact free
  | cons b h ih =>
    have hb := ind b (by simp)
    simp at hb
    have ht : ∀ u ∈ h, ¬ Sp M (joinList C (h.eraseP (fun t => decide (t = u)))) u := by
      intro u hu a
      have ne : b ≠ u := fun e => (List.nodup_cons.mp nd).1 (e.symm ▸ hu)
      apply ind u (by simp [hu])
      apply up a
      unfold Sub joinList
      simp [ne]; grind
    have rec' := ih ht (List.nodup_cons.mp nd).2
    intro bad
    rw [show joinList (joinList P s) (b::h) = add b (joinList (joinList P s) h) by
      funext i; simp [joinList,add]; grind] at bad
    exact rec' (forget M (joinList (joinList C h) s) _ x b
      (by unfold Sub joinList at *; grind)
      (stillFresh s hb (fun z hz => up (inside z hz) (fun _ a => .inl a)))
      (up localSpan (fun _ a => .inl (.inl a))) bad)

/-- An improving contact after pivoting a row minimum was already
improving or is the replacement for an improving contact. -/
theorem orderedFill (E F : α → α → Prop) (row col : α → Nat)
    (a y : α) (price : ∀ j, E a j → col y ≤ col j)
    (fill : ∀ i j, F i j → i ≠ a ∧ j ≠ y ∧ (E i j ∨ E i y ∧ E a j))
    (i j : α) (e : F i j) (lt : col j < row i) :
    j ≠ y ∧ ((E i j ∧ col j < row i) ∨ (E i y ∧ col y < row i ∧ E a j)) := by
  obtain ⟨_,ne,old|⟨touch,source⟩⟩ := fill i j e
  · exact ⟨ne,.inl ⟨old,lt⟩⟩
  exact ⟨ne,.inr ⟨touch,Nat.lt_of_le_of_lt (price j source) lt,source⟩⟩

theorem keepTwo (E : α → Prop) (new : α → Prop) (source : α → Prop)
    (y : α) (pivot : source y)
    (few : ∀ i j k, E i → E j → E k → i = j ∨ i = k ∨ j = k)
    (short : ∀ i j k, source i → source j → source k → i = j ∨ i = k ∨ j = k)
    (trace : ∀ i, new i → i ≠ y ∧ (E i ∨ E y ∧ source i))
    (i j k : α) (a : new i) (b : new j) (c : new k) :
    i = j ∨ i = k ∨ j = k := by
  have := trace i a
  have := trace j b
  have := trace k c
  grind

theorem rows (common k pairs singles missed next : Nat)
    (partition : 2*pairs + singles ≤ common+k) (one : singles ≤ k)
    (screenSize : missed ≤ k) (retired : next ≤ pairs + singles + missed) :
    2*next ≤ common + 4*k := by omega

theorem charge (common k next rest : Nat)
    (half : 2*next ≤ common + 4*k) (drop : 4*rest ≤ 3*k) :
    common + k + (2*next + 20*rest) ≤ 2*common + 20*k := by omega
end LinearMatroid.PivotScreen
