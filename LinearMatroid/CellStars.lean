import LinearMatroid.ProjectedShore
import LinearMatroid.SwapLink

/-! The new Hasse neighbours at a feasible basis form a clique. -/
namespace LinearMatroid.CellStars
open SwapComponents SwapLink ProjectedShore
variable {α : Type} {M : Rank α} {P Z : α → α → Prop} {w x y : α}

structure Cell (M : Rank α) (P Z : α → α → Prop) where
  irr : ∀ a, ¬ Z a a
  tr : ∀ a b c, Z a b → Z b c → Z a c
  inc : ∀ a b, P a b → Z a b
  slack : Mask α → Int
  bit : α → Int
  step : ∀ S a, ¬ S a → slack (add a S) - slack S =
    (M.r (add a S) : Int) - M.r S - bit a
  exactZero : ∀ S, ideal P S → (ideal Z S ↔ slack S = 0)
  nonneg : ∀ S, ideal P S → 0 ≤ slack S

def arc (P Z : α → α → Prop) (a b : α) :=
  Z a b ∧ ¬ P a b ∧ ∀ t, Z a t → ¬ Z t b

def incident (P Z : α → α → Prop) (a b : α) := arc P Z a b ∨ arc P Z b a

variable (c : Cell M P Z)

theorem gap {S : Mask α} (e : arc P Z w x) (i : ideal Z S)
    (a : avail Z S w) (b : avail P S x) (j : avail Z (add w S) x) :
    c.bit w = 1 ∧ c.bit x = 0 ∧ drops M S w x ∧ wins M w S ∧ ¬wins M w (add x S) := by
  have lift (T : Mask α) (t : ideal Z T) : ideal P T :=
    fun u v h => t _ _ (c.inc u v h)
  have z (T : Mask α) (t : ideal Z T) := (c.exactZero _ (lift T t)).mp t
  have si := plus i a
  have z₁ := z S i
  have z₂ := z _ si
  have z₃ := z _ (plus si j)
  have p := plus (lift _ i) b
  have l := c.nonneg _ p
  have wx : w ≠ x := fun h => c.irr x (h ▸ e.1)
  have n : c.slack (add x S) ≠ 0 := fun h =>
    ((c.exactZero _ p).mpr h w x e.1 (Or.inl rfl)).elim wx a.1
  have h₁ := c.step S w a.1
  have h₂ := c.step S x b.1
  have h₃ := c.step _ x j.1
  have s₁ := M.step w S
  have s₂ := M.step x S
  have s₃ := M.step x (add w S)
  have s₄ := M.step w (add x S)
  unfold drops wins
  rw [show add w (add x S) = add x (add w S) by funext t; unfold add; grind] at s₄ ⊢
  omega

def before (Z : α → α → Prop) (w : α) : Mask α := fun t => t ≠ w ∧ ¬ Z w t

include c in
theorem outgoing (e : arc P Z w x) :
    ideal P (before Z w) ∧ avail P (before Z w) x ∧ drops M (before Z w) w x ∧
      c.bit w = 1 ∧ c.bit x = 0 ∧ edge M P w x := by
  let S := before Z w
  have i : ideal Z S := by
    intro u v p h
    exact ⟨fun d => h.2 (d ▸ p), fun q => h.2 (c.tr _ _ _ q p)⟩
  have a : avail Z S w :=
    ⟨fun h => h.1 rfl,fun t h => ⟨fun d => c.irr w (d ▸ h),
      fun z => c.irr w (c.tr _ _ _ z h)⟩⟩
  have b : avail P S x := ⟨fun h => h.2 e.1,fun t p =>
    ⟨fun d => e.2.1 (d ▸ p), fun h => e.2.2 t h (c.inc _ _ p)⟩⟩
  have wx : w ≠ x := fun d => c.irr x (d ▸ e.1)
  have j : avail Z (add w S) x := by
    refine ⟨(more b wx.symm).1,fun t p => ?_⟩
    by_cases d : t = w
    · exact Or.inl d
    · exact Or.inr ⟨d,fun h => e.2.2 t h p⟩
  obtain ⟨one,zero,d,l,n⟩ := gap c e i a b j
  have ii : ideal P S := fun u v p => i _ _ (c.inc u v p)
  exact ⟨ii,b,d,one,zero,dropEdge ii ⟨a.1,fun t p => a.2 _ (c.inc _ _ p)⟩ b wx l n⟩

include c in
theorem incoming (e : arc P Z x w) :
    wins M w (erase (fun t => Z t w) x) ∧ ¬wins M w (fun t => Z t w) := by
  let B : Mask α := fun t => Z t w
  let S := erase B x
  have i : ideal Z S := fun u v p h =>
    ⟨c.tr _ _ _ p h.1, fun d => e.2.2 v (d ▸ p) h.1⟩
  have a : avail Z S x := ⟨fun h => h.2 rfl,fun u p =>
    ⟨c.tr _ _ _ p e.1,fun d => c.irr x (d ▸ p)⟩⟩
  have b : avail P S w :=
    ⟨fun h => c.irr w h.1,fun u p => ⟨c.inc _ _ p,fun d => e.2.1 (d ▸ p)⟩⟩
  have eq : add x S = B := by
    funext t
    have : B x := e.1
    unfold S erase add
    grind
  have j : avail Z (add x S) w := by rw [eq]; exact ⟨c.irr w,fun _ h => h⟩
  have d := (gap c e i a b j).2.2.1
  unfold drops at d
  rw [eq] at d
  exact ⟨d.1,fun h => Nat.ne_of_lt h d.2.symm⟩

include c in
theorem predecessors (a : arc P Z x w) (b : arc P Z y w) (ne : x ≠ y) :
    edge M P x y := by
  let B : Mask α := fun t => Z t w
  let S : Mask α := fun t => B t ∧ t ≠ x ∧ t ≠ y
  have i : ideal P S := by
    intro u v p h
    have z := c.inc _ _ p
    exact ⟨c.tr _ _ _ z h.1,fun d => a.2.2 v (d ▸ z) h.1,fun d => b.2.2 v (d ▸ z) h.1⟩
  have aw : avail P S w := ⟨fun h => c.irr w h.1,fun u p =>
    ⟨c.inc _ _ p,fun d => a.2.1 (d ▸ p),fun d => b.2.1 (d ▸ p)⟩⟩
  have ax : avail P S x := ⟨fun h => h.2.1 rfl,fun u p =>
    ⟨c.tr _ _ _ (c.inc u x p) a.1,fun d => c.irr x (d ▸ c.inc u x p),
     fun d => b.2.2 x (d ▸ c.inc u x p) a.1⟩⟩
  have ay : avail P S y := ⟨fun h => h.2.2 rfl,fun u p =>
    ⟨c.tr _ _ _ (c.inc u y p) b.1,fun d => a.2.2 y (d ▸ c.inc u y p) b.1,
     fun d => c.irr y (d ▸ c.inc u y p)⟩⟩
  have hx : B x := a.1
  have hy : B y := b.1
  have ex : add x S = erase B y := by funext t; unfold S add erase; grind
  have ey : add y S = erase B x := by funext t; unfold S add erase; grind
  have eq : add x (add y S) = B := by funext t; unfold S add; grind
  obtain ⟨l,n⟩ := incoming c a
  have r := (incoming c b).1
  have t : turn M P w x y := by
    refine ⟨S,i,aw,ax,ay,fun d => c.irr x (d ▸ a.1),fun d => c.irr y (d ▸ b.1),ne,
      Rank.smaller (A:=S) (B:=erase B x) (fun _ h => ⟨h.1,h.2.1⟩) l,?_,?_⟩
    · rw [eq]; exact n
    · rw [ex,ey]; exact ⟨fun _ => l,fun _ => r⟩
  exact (edges t).2.2

include c in
theorem clique (a : incident P Z w x) (b : incident P Z w y) (ne : x ≠ y) :
    edge M P x y := by
  rcases a with a|a <;> rcases b with b|b
  · obtain ⟨i,ax,d,_⟩ := outgoing c a
    obtain ⟨_,ay,e,_⟩ := outgoing c b
    exact collision i ax ay ne d e
  · have := (outgoing c a).2.2.2.1
    have := (outgoing c b).2.2.2.2.1
    omega
  · have := (outgoing c a).2.2.2.2.1
    have := (outgoing c b).2.2.2.1
    omega
  · exact predecessors c a b ne

include c in
theorem uniqueOutside {W : Mask α} (cov : FreeShore.covers M P W)
    (a : incident P Z w x) (b : incident P Z w y) (ox : ¬ W x) (oy : ¬ W y) :
    x = y := by
  exact Classical.byContradiction fun ne => (cov _ _ (clique c a b ne)).elim ox oy

end LinearMatroid.CellStars
