import LinearMatroid.TwoPathChanges

namespace LinearMatroid.Two.PathProof
open Offline TwoEndpoints

def L (u : Path) (s q : Nat) (w : Weight) (x : Nat) :=
  ¬ R u s q w x ∧ ¬ A u s q w x

theorem exclusive (u : Path) (s q : Nat) (w : Weight) (x : Nat) (inj : injective w)
    (nd : (labels u).Nodup) : ¬ (R u s q w x ∧ A u s q w x) := by
  obtain ⟨r,h,a,m⟩ := jump u s q w x inj nd
  unfold total at m
  unfold R A
  split at m <;> omega

theorem absent (u : Path) (s q : Nat) (w : Weight) (x : Nat) (inj : injective w)
    (nd : (labels u).Nodup) (miss : x ∉ labels u) : L u s q w x := by
  obtain ⟨r,h,a,m⟩ := jump u s q w x inj nd
  simp only [miss,ite_false,total] at m
  unfold L R A
  omega

/-- Moving all initial keys below the local keys moves the status of each
local key only from rejected towards accepted. -/
theorem monotone (u : Path) (s : Nat) (w : Weight) (x : Nat)
    (inj : injective w) (nd : (labels u).Nodup) :
    (R u s s w x → R u s 0 w x) ∧ (A u s 0 w x → A u s s w x) := by
  induction u using snoc with
  | base => simp [R,A,before,after,c,pathEval]
  | more u xs k j ih =>
    by_cases mem : x ∈ labels (u ++ [(xs,k,j)])
    · rw [labels_step] at mem nd
      obtain ⟨a,b⟩ := ih (List.nodup_append.mp nd).1
      have e := update u xs k j s 0 w x inj nd mem
      have f := update u xs k j s s w x inj nd mem
      have h : idx u xs s 0 w x ≤ idx u xs s s w x :=
        Nat.add_le_add_right (c_mono (Nat.zero_le s) s _ u).1 _
      rw [e.1,e.2,f.1,f.2]
      constructor
      · rintro (r | ⟨na,t⟩)
        · exact Or.inl (a r)
        · exact Or.inr ⟨fun z => na (b z),by omega⟩
      · rintro (r | ⟨na,t⟩)
        · exact Or.inl (b r)
        · exact Or.inr ⟨fun z => na (a z),by omega⟩
    · exact ⟨fun m => ((absent _ s s w x inj nd mem).1 m).elim,
             fun m => ((absent _ s 0 w x inj nd mem).2 m).elim⟩

private theorem idx_mono (u : Path) (xs : IDs) (s q : Nat) (w : Weight)
    {x y : Nat} (h : w y ≤ w x) : idx u xs s q w y ≤ idx u xs s q w x :=
  Nat.add_le_add (cheap_mono w s q u h) (count_mono xs w h)

/-- Any item moving from rejection to live precedes every item
moving from live to acceptance. Neither relation can arise last in
the opposite order while the other item remains live. -/
theorem separated (u : Path) (s : Nat) (w : Weight) (x y : Nat)
    (inj : injective w) (nd : (labels u).Nodup)
    (rx : R u s 0 w x) (lx : L u s s w x) (ly : L u s 0 w y) (ay : A u s s w y) :
    w x < w y := by
  apply Nat.lt_of_not_ge; intro h
  have le := h
  induction u using snoc with
  | base => exact (Nat.lt_irrefl 0 rx).elim
  | more u xs k j ih =>
    have mx : x ∈ labels (u ++ [(xs,k,j)]) := by
      apply Classical.byContradiction; intro miss; exact (absent _ s 0 w x inj nd miss).1 rx
    have my : y ∈ labels (u ++ [(xs,k,j)]) := by
      apply Classical.byContradiction; intro miss; exact (absent _ s s w y inj nd miss).2 ay
    rw [labels_step] at nd mx my
    have h₁ := update u xs k j s 0 w x inj nd mx
    have h₂ := update u xs k j s s w x inj nd mx
    have h₃ := update u xs k j s 0 w y inj nd my
    have h₄ := update u xs k j s s w y inj nd my
    unfold L at lx ly
    rw [h₁.1] at rx
    rw [h₂.1,h₂.2] at lx
    rw [h₃.1,h₃.2] at ly
    rw [h₄.2] at ay
    have l : L u s s w x := ⟨fun r => lx.1 (.inl r),fun a => lx.2 (.inl a)⟩
    have r : L u s 0 w y := ⟨fun r => ly.1 (.inl r),fun a => ly.2 (.inl a)⟩
    have oldX := rx.resolve_right (fun e => ly.1 (.inr ⟨r.2,
      Nat.lt_of_le_of_lt (idx_mono u xs s 0 w le) e.2⟩))
    have oldY := ay.resolve_right (fun e => lx.2 (.inr ⟨l.1,
      Nat.le_trans e.2 (idx_mono u xs s s w le)⟩))
    exact ih (List.nodup_append.mp nd).1 oldX l r oldY

/-- The six possible transitions in the high and low runs. -/
inductive Shade where
  | rr | rl | ra | ll | la | aa
  deriving DecidableEq

def classes (u : Path) (s : Nat) (w : Weight) (x : Nat) : Shade → Prop
  | .rr => R u s 0 w x ∧ R u s s w x
  | .rl => R u s 0 w x ∧ L u s s w x
  | .ra => R u s 0 w x ∧ A u s s w x
  | .ll => L u s 0 w x ∧ L u s s w x
  | .la => L u s 0 w x ∧ A u s s w x
  | .aa => A u s 0 w x ∧ A u s s w x

theorem classify (u : Path) (s : Nat) (w : Weight) (x : Nat)
    (inj : injective w) (nd : (labels u).Nodup) : ∃ b, classes u s w x b := by
  have ⟨l,h⟩ := monotone u s w x inj nd
  by_cases a : A u s 0 w x
  · exact ⟨.aa,a,h a⟩
  by_cases r : R u s s w x
  · exact ⟨.rr,l r,r⟩
  by_cases x₁ : R u s 0 w x
  · by_cases x₂ : A u s s w x
    · exact ⟨.ra,x₁,x₂⟩
    · exact ⟨.rl,x₁,⟨r,x₂⟩⟩
  · by_cases x₂ : A u s s w x
    · exact ⟨.la,⟨x₁,a⟩,x₂⟩
    · exact ⟨.ll,⟨x₁,a⟩,⟨r,x₂⟩⟩

end LinearMatroid.Two.PathProof
