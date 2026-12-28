import LinearMatroid.VirtualRange
import LinearMatroid.Freeze
import LinearMatroid.CountCover

/-! Late completions as unions of predecessor packets. -/
namespace LinearMatroid.VirtualPackets
open InversionMatch OrderRepair VirtualRange Freeze CountCover SwapComponents
variable {α : Type} {P : α → α → Prop} {p : Order α} {H : Mask α}

def packet (P : α → α → Prop) (x : α) : Mask α := fun y => y = x ∨ P y x

def through (P : α → α → Prop) (p : Order α) (H : Mask α) (x : α) : Mask α :=
  fun y => ∃ z, ¬ H z ∧ p.pos z ≤ p.pos x ∧ packet P z y

theorem context (B : Anchors (flip P) (rev p) H) (t : Order α)
    (topo : ∀ x y, P x y → t.pos x < t.pos y)
    (safe : ∀ x y, P x y → p.pos x < p.pos y)
    {x : α} (hx : ¬H x) (y : α) :
    (rev (virtual B (rev t))).pos y < (rev (virtual B (rev t))).pos x ↔
      through P p H x y ∧ y ≠ x := by
  rw [VirtualRange.backwards]
  have fx := fixed B (fun a b e _ _ => (VirtualRange.backwards p a b).mpr (safe b a e)) hx
  constructor
  · intro lt
    have le : B.a x ≤ B.a y := Nat.le_of_not_gt (fun e => Nat.lt_asymm lt (block B (rev t) e))
    refine ⟨?_,fun h => by subst y; exact Nat.lt_irrefl _ lt⟩
    rcases B.attained y with z|⟨u,hu,d,eq⟩
    · omega
    have l : p.pos u ≤ p.pos x := Nat.le_of_not_gt (fun h => by
      have := (VirtualRange.backwards p u x).mpr h
      omega)
    exact ⟨u,hu,l,d.imp Eq.symm id⟩
  · rintro ⟨⟨u,hu,l,d⟩,ne⟩
    have a := B.upper y u hu (Or.imp Eq.symm id d)
    rcases Nat.lt_or_eq_of_le l with lt|eq
    · have := (VirtualRange.backwards p x u).mpr lt
      exact block B (rev t) (by omega)
    cases p.inj eq
    have b := (VirtualRange.backwards t x y).mpr (topo y x (d.resolve_left ne))
    rcases Nat.lt_or_eq_of_le (show B.a x ≤ B.a y by omega) with lt|e
    · exact block B (rev t) lt
    change code B (rev t) x < code B (rev t) y
    unfold code
    rw [e]
    exact Nat.add_lt_add_left b _

def bit (M : Rank α) (X : Mask α) (x : α) (A : Mask α) :=
  M.r (join A X) < M.r (add x (join A X))

/-- X is the part of the packet before the designated occurrence x. -/
theorem flat (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (X : Mask α) (x : α) {A B : Mask α} (sub : Sub A B)
    (eq : M.r (add x (join A X)) + M.r B = M.r (add x (join B X)) + M.r A) :
    bit M X x A ↔ bit M X x B := by
  have := Freeze.dr M xs full sub X
  unfold bit
  constructor
  · omega
  · exact Rank.smaller (fun _ h => Or.imp (sub _) id h)

/-- A helper need only separate nested contexts with different designated bits. -/
theorem decode {g : CountRepair.Poly α} (v : Base g) (x : α)
    (out : Mask α → Prop)
    (cover : ∀ A B, ideal P A → ideal P B → avail P A x → avail P B x →
      Sub A B → inc g x A = inc g x B → (out A ↔ out B))
    {A B : Mask α} (ai : ideal P A) (bi : ideal P B)
    (xa : avail P A x) (xb : avail P B x)
    (a : tight v A) (b : tight v B) (ax : tight v (add x A)) (bx : tight v (add x B)) :
    out A ↔ out B := by
  have ci := idealsCap ai bi
  have xc : avail P (cap A B) x :=
    ⟨fun h => xa.1 h.1, fun y h => ⟨xa.2 y h,xb.2 y h⟩⟩
  have cx := meet v ax bx
  rw [show cap (add x A) (add x B) = add x (cap A B) by funext y; unfold cap add; grind] at cx
  have l : Sub (cap A B) A := fun _ h => h.1
  have r : Sub (cap A B) B := fun _ h => h.2
  have u := cover _ _ ci ai xc xa l (same v x l xa.1 (meet v a b) a cx ax)
  have w := cover _ _ ci bi xc xb r (same v x r xb.1 (meet v a b) b cx bx)
  exact u.symm.trans w

/-- A chain of forced unit drops gives a local rank lower bound. -/
theorem drops (g : CountRepair.Poly α) (x : α) (S : Nat → Mask α)
    (n : Nat) (drop : ∀ i, i < n → inc g x (S (i+1)) < inc g x (S i)) :
    n + inc g x (S n) ≤ inc g x (S 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih (fun i h => drop i (by omega))
    have := drop n (by omega)
    omega

end LinearMatroid.VirtualPackets
