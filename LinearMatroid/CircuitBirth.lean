import LinearMatroid.SwapLink
import LinearMatroid.Freeze

/-! Circuits in a restriction as the complementary prefix grows. -/
namespace LinearMatroid.CircuitBirth
open Classical SwapComponents SwapLink Freeze
noncomputable section
variable {α : Type} {M : Rank α} {A S : Mask α} {x y : α}

def root (M : Rank α) (A S : Mask α) (x : α) :=
  S x ∧ ¬ wins M x (join A (erase S x)) ∧
    ∀ y, S y → y ≠ x → wins M x (join A (erase (erase S x) y))

def circuit (M : Rank α) (A S : Mask α) := ∃ x, root M A S x

theorem rotate (h : root M A S x) (hy : S y) : root M A S y := by
  by_cases ne : y = x
  · subst y; exact h
  let T := join A (erase (erase S x) y)
  have eq : join A (erase S x) = add y T := by
    funext i; simp only [T,join,erase,add]; grind
  have eq' : join A (erase S y) = add x T := by
    have := h.1
    funext i; simp only [T,join,erase,add]; grind
  have a : wins M x T := h.2.2 y hy ne
  have b := h.2.1
  rw [eq] at b
  have c := M.step y T
  have d := M.step y (add x T)
  have comm : add y (add x T) = add x (add y T) := by funext i; simp [add,or_left_comm]
  rw [comm] at d
  unfold wins at a b
  refine ⟨hy,by rw [eq']; unfold wins; rw [comm]; omega,?_⟩
  intro z hz zy
  let R := join A (erase (erase (erase S x) y) z)
  have e : wins M y R := Rank.smaller (B := T) (by
    intro i hi; exact Or.imp_right (fun v => v.1) hi) (by omega)
  by_cases zx : z = x
  · rwa [show join A (erase (erase S y) z) = R by
      funext i; simp only [R,join,erase]; grind]
  have f := h.2.2 z hz zx
  rw [show join A (erase (erase S x) z) = add y R by
    funext i; simp only [R,join,erase,add]; grind] at f
  rw [show join A (erase (erase S y) z) = add x R by
    have := h.1; funext i; simp only [R,join,erase,add]; grind]
  have := M.step x R
  unfold wins at e f ⊢
  rw [show add y (add x R) = add x (add y R) by funext i; simp [add,or_left_comm]]
  omega

theorem atMember (h : circuit M A S) (hy : S y) : root M A S y := by
  obtain ⟨_,p⟩ := h
  exact rotate p hy

/-- Prune a spanning set to a minimal witness, retaining its root. -/
theorem prune (xs : List α) (full : ∀ z, z ∈ xs) (hx : S x)
    (h : ¬ wins M x (join A (erase S x))) :
    ∃ T, Sub T S ∧ root M A T x := by
  suffices aux : ∀ ys : List α, ∀ D : Mask α, Sub D S → D x →
      (¬ wins M x (join A (erase D x))) →
      (∀ y, D y → y ≠ x → y ∉ ys → wins M x (join A (erase (erase D x) y))) →
      ∃ T, Sub T S ∧ root M A T x from
    aux xs S (fun _ p => p) hx h (fun i _ _ no => False.elim (no (full i)))
  intro ys
  induction ys with
  | nil =>
    intro D sub mem lose old
    exact ⟨D,sub,mem,lose,fun i hi ne => old i hi ne (by simp)⟩
  | cons y ys ih =>
    intro D sub mem lose old
    by_cases cut : D y ∧ y ≠ x ∧ ¬ wins M x (join A (erase (erase D x) y))
    · have eq : erase (erase D x) y = erase (erase D y) x := by
        funext i; unfold erase; grind
      apply ih (erase D y) (fun i hi => sub i hi.1) ⟨mem,cut.2.1.symm⟩ (eq ▸ cut.2.2)
      intro i hi ne no
      exact Rank.smaller (fun _ a => Or.imp_right
        (fun v => ⟨⟨v.1.1.1,v.1.2⟩,v.2⟩) a) (old i hi.1 ne (by simp [no,hi.2]))
    apply ih D sub mem lose
    intro i hi ne no
    by_cases iy : i = y
    · subst i; exact Classical.byContradiction (fun bad => cut ⟨hi,ne,bad⟩)
    exact old i hi ne (by simp [iy,no])


/-- Every member of a disappearing circuit belongs to a strictly
smaller circuit appearing at this very step. -/
theorem split (xs : List α) (full : ∀ z, z ∈ xs)
    (h : circuit M A S) (gone : ¬ circuit M (add y A) S) (hx : S x) :
    ∃ T, T x ∧ Sub T S ∧ (∃ z, S z ∧ ¬ T z) ∧
      circuit M (add y A) T ∧ ¬ circuit M A T := by
  have a := atMember h hx
  have b : ¬ wins M x (join (add y A) (erase S x)) :=
    fun w => a.2.1 (Rank.smaller (fun _ v => Or.imp_left Or.inr v) w)
  obtain ⟨T,sub,r⟩ := prune xs full hx b
  have proper : ∃ z, S z ∧ ¬ T z := by
    apply Classical.byContradiction
    intro no
    have eq : S = T := by
      funext i
      exact propext ⟨fun hi => Classical.byContradiction (fun t => no ⟨i,hi,t⟩),sub i⟩
    exact gone (eq.symm ▸ (show circuit M (add y A) T from ⟨x,r⟩))
  refine ⟨T,r.1,sub,proper,⟨x,r⟩,?_⟩
  obtain ⟨z,hz,nz⟩ := proper
  intro old
  exact (atMember old r.1).2.1 (Rank.smaller (fun i v => Or.imp_right
    (fun u => ⟨⟨sub i u.1,u.2⟩,fun eq => nz (eq ▸ u.1)⟩) v)
    (a.2.2 z hz (fun eq => nz (eq.symm ▸ r.1))))

/-- A new circuit after adding y is precisely a circuit through y
before the step, with y removed. Here y is an old greedy winner. -/
theorem birth (free : ¬ S y) (old : wins M y A) :
    (circuit M (add y A) S ∧ ¬ circuit M A S) ↔ root M A (add y S) y := by
  have eraseY : erase (add y S) y = S := by funext i; unfold erase add; grind
  constructor
  · rintro ⟨⟨c,h⟩,no⟩
    have ready : wins M c (join A (erase S c)) := by
      apply Classical.byContradiction
      intro bad
      apply no
      exact ⟨c,h.1,bad,fun z s ne => Rank.smaller
        (fun _ v => Or.imp_left Or.inr v) (h.2.2 z s ne)⟩
    have first : root M A (add y S) c := by
      have cy : c ≠ y := fun e => free (e ▸ h.1)
      have e : join A (erase (add y S) c) = join (add y A) (erase S c) := by
        funext i; unfold join erase add; grind
      refine ⟨Or.inr h.1,e.symm ▸ h.2.1,?_⟩
      intro z hz ne
      by_cases zy : z = y
      · rw [show erase (erase (add y S) c) z = erase S c by
          funext i; unfold erase add; grind]
        exact ready
      rw [show join A (erase (erase (add y S) c) z) =
          join (add y A) (erase (erase S c) z) by
            funext i; unfold join erase add; grind]
      exact h.2.2 z (hz.resolve_left zy) ne
    exact rotate first (Or.inl rfl)
  · intro r
    have someS : ∃ c, S c := by
      apply Classical.byContradiction
      intro no
      have e : join A (erase (add y S) y) = A := by
        rw [eraseY]; funext i; unfold join; grind
      exact r.2.1 (e.symm ▸ old)
    have aux (c : α) (hc : S c) : root M A (add y S) c := rotate r (.inr hc)
    constructor
    · obtain ⟨c,hc⟩ := someS
      have q := aux c hc
      refine ⟨c,hc,?_,?_⟩
      · rw [show join (add y A) (erase S c) = join A (erase (add y S) c) by
          funext i; unfold join erase add; grind]
        exact q.2.1
      intro z hz ne
      rw [show join (add y A) (erase (erase S c) z) =
          join A (erase (erase (add y S) c) z) by
            funext i; unfold join erase add; grind]
      exact q.2.2 z (.inr hz) ne
    · rintro ⟨c,h⟩
      have q := (aux c h.1).2.2 y (.inl rfl) (fun e => free (e.symm ▸ h.1))
      rw [show erase (erase (add y S) c) y = erase S c by
        funext i; unfold erase add; grind] at q
      exact h.2.1 q

/-- Removing a birth pivot from the old optimum after contracting X
is necessary and sufficient if some circuit born there lies in X. -/
theorem drop (xs : List α) (full : ∀ z, z ∈ xs) (old : wins M y A) (free : ¬ S y) :
    ¬ wins M y (join A S) ↔
      ∃ T, Sub T S ∧ circuit M (add y A) T ∧ ¬ circuit M A T := by
  constructor
  · intro lost
    have e : erase (add y S) y = S := by funext i; unfold erase add; grind
    obtain ⟨D,sub,r⟩ := prune xs full (S := add y S) (x := y)
      (M := M) (A := A) (.inl rfl) (by rw [e]; exact lost)
    refine ⟨erase D y,fun i h => (sub i h.1).resolve_left h.2,?_⟩
    apply (birth (fun h => h.2 rfl) old).mpr
    rw [show add y (erase D y) = D by have := r.1; funext i; unfold erase add; grind]
    exact r
  · rintro ⟨T,sub,h⟩ w
    have no : ¬ T y := fun t => free (sub y t)
    have r := (birth no old).mp h
    have e : erase (add y T) y = T := by funext i; unfold erase add; grind
    apply r.2.1
    rw [e]
    exact Rank.smaller (fun i v => Or.imp_right (sub i) v) w


/-- For a batch label it suffices to know whether a circuit containing
it existed at *any* earlier prefix, with the rest of the circuit
already present or contracted. Its later disappearance is immaterial. -/
theorem batchLoss (xs : List α) (full : ∀ z, z ∈ xs) (hx : S x)
    (prefixes : Mask α → Prop) (current : prefixes A)
    (past : ∀ I, prefixes I → Sub I A) :
    ¬ wins M x (join A (erase S x)) ↔
      ∃ I D, prefixes I ∧ Sub D S ∧ D x ∧ circuit M I D := by
  constructor
  · intro lost
    obtain ⟨D,sub,h⟩ := prune xs full hx lost
    exact ⟨A,D,current,sub,h.1,x,h⟩
  · rintro ⟨I,D,pre,sub,mem,h⟩ w
    apply (atMember h mem).2.1
    exact Rank.smaller (fun i v => Or.imp (past I pre i)
      (fun t => ⟨sub i t.1,t.2⟩) v) w

/-- All members of a new circuit are possible partners when the
incoming elements are unconstrained by the partial order. -/
theorem partners {p : α → α → Prop} (h : circuit M A S) (i : ideal p A)
    (ready : ∀ z, S z → avail p A z)
    (hx : S x) (hy : S y) (ne : x ≠ y) : edge M p x y := by
  let D := join A (erase (erase S x) y)
  have v := atMember h hx
  have down : ideal p D := by
    intro a b rel mem
    rcases mem with m|m
    · exact .inl (i a b rel m)
    · exact .inl ((ready b m.1.1).2 a rel)
  have ax := ready x hx
  have ay := ready y hy
  have rx : avail p D x :=
    ⟨fun m => (m.resolve_left ax.1).1.2 rfl,fun a e => .inl (ax.2 a e)⟩
  have ry : avail p D y :=
    ⟨fun m => (m.resolve_left ay.1).2 rfl,fun a e => .inl (ay.2 a e)⟩
  apply SwapLink.dropEdge down rx ry ne (v.2.2 y hy ne.symm)
  rw [show add y D = join A (erase S x) by
    funext z; unfold D join add erase; grind]
  exact v.2.1

end
end LinearMatroid.CircuitBirth
