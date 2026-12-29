import LinearMatroid.ProbePool

/-! A single common anchor is decisive if both sets of comparison
outcomes against it cover its rectangle. -/
namespace LinearMatroid.AnchorBarrier
open Classical
variable {α : Type}

def gain (M : Rank α) (A : Mask α) (x : α) := M.r A < M.r (add x A)

/-- Extend the two predecessor masks by assigning each outsider to
a side on which it is already spanned. Diminishing returns preserves
both ranks as the masks grow. -/
theorem complete (M N : Rank α) (xs : List α) (F G : Mask α)
    (blocked : ∀ x ∈ xs, ¬ (gain M F x ∧ gain N G x)) :
    ∃ A B, Sub F A ∧ Sub G B ∧ M.r A = M.r F ∧ N.r B = N.r G ∧
      ∀ x ∈ xs, A x ∨ B x := by
  induction xs with
  | nil => exact ⟨F,G,fun _ h => h,fun _ h => h,rfl,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨A,B,fa,gb,ma,nb,all⟩ := ih (fun z hz => blocked z (by simp [hz]))
    have no := blocked x (by simp)
    by_cases h : gain M A x
    · have stop : ¬ gain N B x :=
        fun u => no ⟨Rank.smaller fa h,Rank.smaller gb u⟩
      have := N.step x B
      unfold gain at stop
      refine ⟨A,add x B,fa,fun _ hz => .inr (gb _ hz),ma,by omega,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|tail
      · exact .inr (.inl rfl)
      · exact Or.imp_right Or.inr (all z tail)
    · have := M.step x A
      unfold gain at h
      refine ⟨add x A,B,fun _ hz => .inr (fa _ hz),gb,by omega,nb,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|tail
      · exact .inl (.inl rfl)
      · exact Or.imp_left Or.inr (all z tail)

theorem escape (M N : Rank α) (mm : RectangleSpan.Mono M)
    (mn : RectangleSpan.Mono N) (xs : List α) (Y : Mask α) (y : α)
    (exclude : ∀ A B : Mask α, (∀ z, Y z → z ≠ y → A z ∨ B z) →
      (∀ x ∈ xs, A x ∨ B x) → ¬(gain M A y ∧ gain N B y))
    (F G : Mask α) (fy : gain M F y) (gy : gain N G y)
    (anchors : ∀ z, Y z → z ≠ y → F z ∨ G z) :
    ∃ x ∈ xs, gain M F x ∧ gain N G x := by
  apply Classical.byContradiction
  intro no
  obtain ⟨A,B,fa,gb,ma,nb,all⟩ := complete M N xs F G
    (fun x hx h => no ⟨x,hx,h⟩)
  apply exclude A B (fun z hz ne => Or.imp (fa z) (gb z) (anchors z hz ne)) all
  have up (U V : Mask α) (h : Sub U V) : Sub (add y U) (add y V) :=
    fun z => Or.imp_right (h z)
  have l := mm (up F A fa)
  have r := mn (up G B gb)
  unfold gain at *
  constructor <;> omega

/-- The global hypothesis is the incompatibility of opposite greedy
wins when every outside label is visible. P may depend on y. -/
theorem noDouble (M N : Rank α) (X Y P : Mask α) (y : α)
    (full : ∀ F G : Mask α, gain M F y → gain N G y →
      (∀ z, Y z → z ≠ y → F z ∨ G z) →
      ∃ x, X x ∧ gain M F x ∧ gain N G x)
    (hit : ∀ F G : Mask α, ∀ x, X x → gain M F x → gain N G x →
      ∃ p, P p ∧ gain M F p ∧ gain N G p)
    (F G : Mask α) (anchors : ∀ z, Y z → z ≠ y → F z ∨ G z)
    (visible : ∀ p, P p → F p ∨ G p) :
    ¬ (gain M F y ∧ gain N G y) := by
  rintro ⟨left,right⟩
  obtain ⟨x,hx,a,b⟩ := full F G left right anchors
  obtain ⟨p,hp,c,d⟩ := hit F G x hx a b
  have same (A : Mask α) (h : A p) : add p A = A := by
    funext z; simp [add]; grind
  unfold gain at c d
  rcases visible p hp with h|h
  · rw [same F h] at c; omega
  · rw [same G h] at d; omega

theorem overlap (m k a b u v : Nat) (size : 2*k < m)
    (left : a+u=m) (right : b+v=m) (disjoint : a+b ≤ m) :
    k < u ∨ k < v := by omega

/-- Any intersection can be moved to the middle. A deficit of
earlier anchors is covered by later forward winners, and conversely. -/
theorem balance (k l r later earlier : Nat)
    (size : l+r=2*k) (a : k ≤ l+later) (b : k ≤ r+earlier) :
    (l ≤ k ∧ k-l ≤ later ∧ r-(k-l)=k) ∨
    (r ≤ k ∧ k-r ≤ earlier ∧ l-(k-r)=k) := by omega

inductive Block where
  | left | right | centre
  deriving DecidableEq

/-- Check the binary identity decomposition entry by entry.
An off-diagonal entry may still have both indices in one block. -/
theorem factor (row col : Block) (diag : Bool)
    (same : diag = true → row = col) :
    let l := decide (row = .left)
    let r := decide (col = .right)
    let c := decide (col = .centre)
    let grid := l && r
    let sides := diag && (!c)
    let middle := (diag && c) ^^ (l && c)
    let extra := l && (r || c)
    (grid ^^ sides ^^ middle ^^ extra) = diag := by
  cases row <;> cases col <;> cases diag <;> first | rfl | contradiction

/-- At queried source a, target b and centre i, only their grid cell
can escape both forms. A centre column j has left reading 1+[i=j]
and right reading [i=j]. -/
theorem middle (same : Bool) : ((true ^^ same) && same) = false := by
  cases same <;> decide

/-- Any fixed set of questions separating both completions must
contain the distinguishing comparison. -/
theorem forced {Q : Type} (ask : Q → Prop) (x : Q) (p q : Q → Bool)
    (others : ∀ z, z ≠ x → p z = q z)
    (separate : ¬ ∀ z, ask z → p z = q z) : ask x := by
  apply Classical.byContradiction
  intro h
  exact separate (fun z hz => others z (fun e => h (e ▸ hz)))

end LinearMatroid.AnchorBarrier
