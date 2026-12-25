import LinearMatroid.TreeSpans

/-! Hidden chains of completed unions for crossing rows. -/
namespace LinearMatroid.PrefixUnions
open LaminarScreen TreeSpans
variable {α : Type} (M : Rank α) (time : α → Nat) (R : Mask α → Prop)

def done (k : Nat) : Mask α := fun x =>
  ∃ S, R S ∧ M.r (before time S k) = M.r S ∧ S x

def chain : Mask α → Prop := fun A => ∃ k, A = done M time R k

variable {M time R} (xs : List α) (full : ∀ x, x ∈ xs)
include full

theorem grow {i j : Nat} (h : i ≤ j) :
    Sub (done M time R i) (done M time R j) := by
  rintro x ⟨S,s,a,u⟩
  have lo := rankMono M xs full (U := before time S i) (V := before time S j)
    (fun _ b => ⟨b.1,Nat.lt_of_lt_of_le b.2 h⟩)
  have hi := rankMono M xs full (U := before time S j) (V := S) (fun _ b => b.1)
  exact ⟨S,s,by omega,u⟩

theorem nested {A B : Mask α} (a : chain M time R A) (b : chain M time R B) :
    Sub A B ∨ Sub B A := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  exact (Nat.le_total i j).imp (grow xs full) (grow xs full)

/-- The whole union is spanned by its own early labels. -/
theorem saturated (k : Nat) :
    M.r (before time (done M time R k) k) = M.r (done M time R k) := by
  let A := done M time R k
  let B := before time A k
  have h : ∀ x, A x → ¬M.r B < M.r (add x B) := by
    rintro x ⟨S,s,eq,hx⟩ inc
    apply flat xs full (fun _ a => a.1) hx eq
    exact Rank.smaller (fun z a => ⟨⟨S,s,eq,a.1⟩,a.2⟩) inc
  have e := absorbed xs full h
  rw [show (fun x => B x ∨ A x) = A by
    funext x; exact propext ⟨fun p => p.elim And.left id,Or.inr⟩] at e
  exact e.symm

theorem retain {y : α} (c : covered M R time y) : covered M (chain M time R) time y := by
  obtain ⟨S,s,hy,e⟩ := c
  exact ⟨done M time R (time y),⟨_,rfl⟩,⟨S,s,e,hy⟩,saturated xs full _⟩

omit full in
theorem initial {a b : α} (p : ∀ S, R S → S b → S a)
    {A : Mask α} (c : chain M time R A) (hb : A b) : A a := by
  obtain ⟨k,rfl⟩ := c
  obtain ⟨S,s,e,h⟩ := hb
  exact ⟨S,s,e,p S s h⟩

/- A row across the next path child contains all earlier attachments.
This also applies when the sweep has skipped some intermediate nodes. -/
omit full in
theorem spine {ι : Type} (level : ι → Nat) (group : α → ι)
    (rowLevel : Mask α → Nat)
    (below : ∀ S, R S → ∀ x, S x → level (group x) ≤ rowLevel S)
    (whole : ∀ S, R S → ∀ x, level (group x) < rowLevel S → S x)
    {a b : α}
    (same : ∀ S, R S → level (group a) = level (group b) →
       level (group b) = rowLevel S → S b → S a)
    (ab : level (group a) ≤ level (group b))
    {A : Mask α} (c : chain M time R A) (hb : A b) : A a := by
  apply initial _ c hb
  intro S s h
  have := below S s b h
  by_cases eq : level (group a) = rowLevel S
  · exact same S s (by omega) (by omega) h
  exact whole S s a (by omega)

end LinearMatroid.PrefixUnions
