import LinearMatroid.InversionMatch
import LinearMatroid.SwapComponents

/-! Prefix shattering on labels without short comparisons forces
an entire antichain of simultaneous changes. See SWING.md. -/
namespace LinearMatroid.Swing
open InversionMatch SwapComponents
variable {α : Type} (M : Rank α) (p : α → α → Prop)

def Legal (q : Order α) := ∀ a b, p a b → q.pos a < q.pos b

/-- All labels that precede some member of T strictly. -/
def before (T : Mask α) : Mask α := fun a => ∃ b, T b ∧ p a b
def late (T : Mask α) : Mask α :=
  fun b => ¬ T b ∧ ∀ a, T a → ¬ p a b

/-- For any x in T, put x first or last among T. Even after learning
the corresponding star of comparisons, both outcomes remain possible.
Shattering by hard prefixes implies these two directed witnesses. -/
def Extremes (T : Mask α) :=
  ∀ x, T x →
    (∃ q, Legal p q ∧ win M q x ∧ ∀ y, T y → y ≠ x → q.pos y < q.pos x) ∧
    (∃ q, Legal p q ∧ ¬ win M q x ∧ ∀ y, T y → y ≠ x → q.pos x < q.pos y)

def Crosses (A B : Mask α) (x : α) :=
  M.r A < M.r (add x A) ∧ M.r (add x B) ≤ M.r B

theorem swing {T : Mask α} (e : Extremes M p T) :
    (∀ x y, T x → T y → ¬ p x y) ∧
    ∀ x, T x → Crosses M (fun y => before p T y ∨ (T y ∧ y ≠ x)) (late p T) x := by
  constructor
  · intro x y tx ty xy
    obtain ⟨q,l,_,f⟩ := (e x tx).1
    have a := l _ _ xy
    by_cases h : y = x
    · subst y; omega
    exact Nat.lt_asymm a (f y ty h)
  intro x tx
  obtain ⟨⟨q,l,w,f⟩,u,g,h,b⟩ := e x tx
  constructor
  · refine Rank.smaller ?_ w
    rintro y (⟨z,tz,yz⟩ | ⟨ty,ne⟩)
    · have a := l _ _ yz
      by_cases eq : z = x
      · subst z; exact a
      exact Nat.lt_trans a (f z tz eq)
    · exact f y ty ne
  · apply Nat.le_of_not_gt
    intro gain
    apply h
    refine Rank.smaller ?_ gain
    intro y earlier
    change u.pos y < u.pos x at earlier
    have up (z : α) (tz : T z) : u.pos y < u.pos z := by
      by_cases eq : z = x
      · subst z; exact earlier
      exact Nat.lt_trans earlier (b z tz eq)
    exact ⟨fun ty => Nat.lt_irrefl _ (up y ty),fun z tz zy =>
      Nat.lt_asymm (up z tz) (g _ _ zy)⟩

/-- The two contexts lift to ideals with common intersection A. -/
theorem contexts {T : Mask α} (tr : ∀ a b c, p a b → p b c → p a c)
    (anti : ∀ x y, T x → T y → ¬ p x y) :
    Sub (before p T) (late p T) ∧
    ideal p (fun x => before p T x ∨ T x) ∧ ideal p (late p T) := by
  constructor
  · rintro x ⟨z,tz,xz⟩
    exact ⟨fun tx => anti x z tx tz xz,
      fun y ty yx => anti y z ty tz (tr y x z yx xz)⟩
  constructor
  · rintro a b ab (⟨z,tz,bz⟩ | tb)
    · exact Or.inl ⟨z,tz,tr a b z ab bz⟩
    · exact Or.inl ⟨b,tb,ab⟩
  · intro a b ab h
    exact ⟨fun ta => h.2 a ta ab,fun z tz za => h.2 z tz (tr z a b za ab)⟩

def attach (A : Mask α) (t : List α) : Mask α := fun y => A y ∨ y ∈ t

theorem count {T : Mask α} (e : Extremes M p T) (t : List α)
    (nd : t.Nodup) (mem : ∀ y ∈ t, T y) :
    M.r (attach (before p T) t) = M.r (before p T) + t.length ∧
    M.r (attach (late p T) t) = M.r (late p T) := by
  induction t with
  | nil =>
    have eq (A : Mask α) : attach A [] = A := by funext y; simp [attach]
    simp [eq]
  | cons x t ih =>
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    have mt : ∀ y ∈ t, T y := fun y u => mem y (by simp [u])
    obtain ⟨a,b⟩ := ih nd' mt
    have eq (A : Mask α) : attach A (x::t) = add x (attach A t) := by
      funext y; simp [attach,add,or_left_comm]
    obtain ⟨u,v⟩ := (swing M p e).2 x (mem x (by simp))
    have g : M.r (attach (before p T) t) < M.r (add x (attach (before p T) t)) :=
      Rank.smaller (fun y h => h.imp_right (fun yt =>
        ⟨mt y yt,fun ne => fresh (ne ▸ yt)⟩)) u
    have z := M.diminish x (late p T) (attach (late p T) t) (fun _ h => Or.inl h)
    have := M.step x (attach (late p T) t)
    have := M.step x (attach (before p T) t)
    rw [eq,eq,List.length_cons]
    omega
end LinearMatroid.Swing
