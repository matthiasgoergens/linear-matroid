import LinearMatroid.RankSlack
import LinearMatroid.TreeSpans

/-! Local closure times for growing families of active sets. -/
namespace LinearMatroid.LocalTimes
open RankSlack LaminarScreen TreeSpans Classical
variable {α : Type} (M : Rank α) (w p : α → Nat) (A : Nat → Mask α → Prop)

def spans (X : Mask α) (x : α) := ¬ M.r X < M.r (add x X)

variable (D : Nat → Mask α → Mask α)

def Prices := ∀ x t, p x ≤ t ↔
  w x ≤ t ∨ ∃ S, A t S ∧ S x ∧ spans M (fun z => D t S z ∨ early w S t z) x

/-- A chain of active components containing x has a largest member at each time. -/
def Top (t : Nat) (S : Mask α) := A t S ∧
  ∀ U, A t U → ∀ x, S x → U x → Sub U S

def support (S : Mask α) (t : Nat) : Mask α :=
  fun x => D t S x ∨ (S x ∧ w x ≤ t ∧ p x = w x)

variable {M w p A D} {S : Mask α} {x : α} {t m : Nat}
variable (xs : List α) (full : ∀ x, x ∈ xs)
include full

theorem through {X Y : Mask α} (hx : spans M Y x)
    (hy : ∀ y, Y y → spans M X y) : spans M X x := by
  intro gain
  have eq := absorbed xs full hy
  have inc := rankMono M xs full (U := add x X)
    (V := add x (fun z => X z ∨ Y z)) (fun _ h => h.imp id Or.inl)
  apply hx
  apply Rank.smaller (B := fun z => X z ∨ Y z) (fun _ h => Or.inr h)
  omega

variable (price : Prices M w p A D)
    (grow : ∀ i j, i ≤ j → ∀ U, A i U → ∃ V, A j V ∧ Sub U V)
    (keep : ∀ i j, i ≤ j → ∀ U V, A i U → A j V → Sub U V → Sub (D i U) (D j V))
include price keep

/-- A time-increasing closure process is flat on each active component. -/
theorem localFlat (top : Top A t S) (sx : S x) (late : t < p x) :
    M.r (fun z => D t S z ∨ early p S t z) <
    M.r (add x (fun z => D t S z ∨ early p S t z)) := by
  apply Classical.byContradiction
  intro no
  apply Nat.not_le_of_gt late
  apply (price x t).2
  refine Or.inr ⟨S,top.1,sx,through xs full no ?_⟩
  rintro y (d|⟨sy,py⟩)
  · exact flat xs full (fun _ z => z) (Or.inl d) rfl
  rcases (price y t).1 py with h | ⟨U,a,u,sp⟩
  · exact flat xs full (fun _ z => z) (Or.inr ⟨sy,h⟩) rfl
  · have sub := top.2 U a y sy u
    exact fun gain => sp (Rank.smaller (fun z e => e.imp
      (keep t t (Nat.le_refl _) U S a top.1 sub z) (fun h => ⟨sub z h.1,h.2⟩)) gain)

/-- At most the residual rank many distinct times remain. -/
theorem bill {B : Mask α}
    (tops : ∀ j, t ≤ j → ∃ U, Top A j U ∧ Sub S U ∧ Sub B (D j U))
    (seq : Later p S t m) :
    M.r (fun z => B z ∨ early w S t z) + m ≤ M.r (fun z => B z ∨ S z) := by
  let F := fun j z => B z ∨ early p S j z
  have hsub := rankMono M xs full (U := fun z => B z ∨ early w S t z) (V := F t)
    (fun z e => e.imp id (fun h => ⟨h.1,(price z t).2 (Or.inl h.2)⟩))
  suffices M.r (F t) + m ≤ M.r (fun z => B z ∨ S z) by omega
  clear hsub
  induction seq with
  | empty t => exact rankMono M xs full (fun _ h => h.imp id And.left)
  | @step x t m sx lt _ ih =>
    obtain ⟨U,top,sub,base⟩ := tops t (Nat.le_refl _)
    have gain : M.r (F t) < M.r (add x (F t)) :=
      Rank.smaller (fun z e => e.imp (base z) (fun h => ⟨sub z h.1,h.2⟩))
        (localFlat xs full price keep top (sub x sx) lt)
    have up := rankMono M xs full (U := add x (F t)) (V := F (p x)) (by
      rintro z (rfl|b|h)
      · exact Or.inr ⟨sx,Nat.le_refl _⟩
      · exact Or.inl b
      exact Or.inr ⟨h.1,Nat.le_trans h.2 (Nat.le_of_lt lt)⟩)
    specialize ih (fun j hj => tops j (by omega))
    omega

include grow
/-- Only self-timed labels are needed to span the reached portion of a component. -/
theorem witness (top : Top A t S) (sx : S x) (px : p x ≤ t) :
    spans M (support w p D S t) x := by
  have h (j : Nat) (hj : j ≤ t) (y : α) (sy : S y) (py : p y ≤ j) :
      spans M (support w p D S t) y := by
    induction j using Nat.strongRecOn generalizing y with
    | ind j ih =>
      have self := (price y (w y)).2 (Or.inl (Nat.le_refl _))
      by_cases eq : p y = w y
      · exact flat xs full (fun _ z => z) (Or.inr ⟨sy,by omega,eq⟩) rfl
      rcases (price y (p y)).1 (Nat.le_refl _) with e|⟨U,a,u,sp⟩
      · omega
      obtain ⟨V,av,uv⟩ := grow (p y) t (by omega) U a
      have vs := top.2 V av y sy (uv y u)
      apply through xs full sp
      rintro z (d|⟨uz,wz⟩)
      · have b := keep (p y) t (by omega) U S a top.1 (fun z h => vs z (uv z h))
        exact flat xs full (fun _ h => h) (Or.inl (b z d)) rfl
      have sz := vs z (uv z uz)
      have pz := (price z (w z)).2 (Or.inl (Nat.le_refl _))
      by_cases e : p z = w z
      · exact flat xs full (fun _ b => b) (Or.inr ⟨sz,by omega,e⟩) rfl
      exact ih (p z) (by omega) (by omega) z sz (Nat.le_refl _)
  exact h t (Nat.le_refl _) x sx px


open LocalOrder
omit grow in
/-- A transcript charging the support endpoints suffices for transfer.
The list is a second order, expensive first. -/
theorem transfer {Z : Mask α}
    (tops : ∀ y, p y < w y → ∃ S, Top A (p y) S ∧ S y)
    (up : ∀ i j, i ≤ j → ∀ U, A i U → ∃ V, A j V ∧ Sub U V)
    (cert : ∀ y t, (∃ a, xs = a ++ y::t) → p y < w y → ¬Z y →
      ∀ S, Top A (p y) S → S y →
      ∀ x, support w p D S (p y) x → ¬Z x → x ∈ t) :
    tally (fun y t => p y < w y ∧ takeItem M allItems y t) xs ≤ M.r Z := by
  let D := fun y t => p y < w y ∧ takeItem M allItems y t
  have aux (ys : List α) (tail : ∃ a, xs = a ++ ys) :
      tally D ys + tally (pick M Z allItems) ys ≤ tally (takeItem M allItems) ys := by
    induction ys with
    | nil => simp [tally]
    | cons y t ih =>
      obtain ⟨a,e⟩ := tail
      specialize ih ⟨a ++ [y],by simp [e]⟩
      have yes (h : pick M Z allItems y t) : takeItem M allItems y t ∧ ¬D y t := by
        refine ⟨⟨trivial,Rank.smaller (fun _ g => Or.inr g) h.2⟩,?_⟩
        intro d
        have nz : ¬Z y := fun z => flat xs full (M := M) (S := pool Z allItems t)
          (fun _ b => b) (Or.inl z) rfl h.2
        obtain ⟨S,s,sy⟩ := tops y d.1
        apply witness xs full price up keep s sy (Nat.le_refl _)
        apply Rank.smaller _ h.2
        intro x hx
        by_cases zx : Z x
        · exact Or.inl zx
        exact Or.inr ⟨cert y t ⟨a,e⟩ d.1 nz S s sy x hx zx,trivial⟩
      have dwin : D y t → takeItem M allItems y t := And.right
      rw [tally,tally,tally]
      grind
  have a := aux xs ⟨[],rfl⟩
  have b := total M Z allItems xs
  rw [show pool Z allItems xs = allItems by funext x; simp [pool,seen,full,allItems]] at b
  rw [greedy_rank,show seen allItems xs = allItems by funext x; simp [seen,full]] at a
  change tally D xs ≤ _
  omega
end LinearMatroid.LocalTimes
