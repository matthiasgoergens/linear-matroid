import LinearMatroid.TableRoute

/-! Two simultaneous binary splits witness a new four-row date.
Coordinates are indexed by true priority only in this proof. -/
namespace LinearMatroid.XorFour
open TableRounds TableRoute
abbrev Row := Nat → Bool

def diff (a b : Row) : Row := fun i => a i ^^ b i

def hit (a b c d : Row) (x : Nat) :=
  first id (diff a b) (diff c d) x

def simultaneous (a b c d : Row) (z : Nat) :=
  first id a b z ∧ first id c d z ∧ ∃ i < z, a i ≠ c i

private theorem least {p : Nat → Prop} {n : Nat} (h : p n) :
    ∃ i ≤ n, p i ∧ ∀ j < i, ¬ p j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases w : ∃ j < n, p j
    · obtain ⟨j,l,v⟩ := w
      obtain ⟨i,b,u⟩ := ih j l v
      exact ⟨i,by omega,u⟩
    exact ⟨n,(Nat.le_refl _),h,fun j l v => w ⟨j,l,v⟩⟩

private theorem swap (a b c d : Bool) :
    ((a ^^ b) = (c ^^ d)) ↔ ((a ^^ c) = (b ^^ d)) := by decide +revert

theorem regroup {a b c d : Row} {x : Nat} (h : hit a b c d x) :
    hit a c b d x :=
  ⟨fun e => h.1 ((swap _ _ _ _).mpr e),fun i l => (swap _ _ _ _).mp (h.2 i l)⟩

theorem reversePair {a b c d : Row} {x : Nat} (h : hit a b c d x) :
    hit a b d c x := by
  have e : diff d c = diff c d := by funext i; exact Bool.xor_comm _ _
  unfold hit
  rw [e]
  exact h

/-- Once two pairs have separated from each other, their internal
first differences must coincide unless the answer was already known. -/
theorem later {a b c d : Row} {x y : Nat} (h : hit a b c d x)
    (sep : a y ≠ c y) (early : ∀ i ≤ y, a i = b i)
    (ab : ¬ first id a b x) (cd : ¬ first id c d x) :
    ∃ z < x, simultaneous a b c d z := by
  have w : ∃ i < x, a i ≠ b i := by
    apply Classical.byContradiction
    intro no
    have e : ∀ i < x, a i = b i := fun i l =>
      Classical.byContradiction fun v => no ⟨i,l,v⟩
    have ex : a x = b x := Classical.byContradiction fun v => ab ⟨v,e⟩
    apply cd
    constructor
    · intro f
      apply h.1
      simp [diff,ex,show c x = d x from f]
    intro i l
    have eq := h.2 i l
    simpa [diff,e i l] using eq.symm
  obtain ⟨i,l,v⟩ := w
  obtain ⟨z,bz,nz,minz⟩ := least (p := fun j => a j ≠ b j) v
  have prev : ∀ j < z, a j = b j := fun j k => Classical.byContradiction (minz j k)
  refine ⟨z,by omega,⟨nz,prev⟩,⟨?_,?_⟩,y,?_,sep⟩
  · intro eq
    have f := h.2 z (by omega)
    apply nz
    simpa [diff,show c z = d z from eq] using f
  · intro j k
    have f := h.2 j (by omega)
    simpa [diff,prev j k] using f.symm
  · exact Nat.lt_of_not_ge fun g => nz (early z g)

/-- An omitted row can be replaced by a best table match.
Any strictly later match makes x an old pair date. -/
theorem closest {q d r : Row} {x : Nat} (h : first id q d x)
    (best : beats id q r d) (fresh : ¬ first id d r x) :
    first id q r x := by
  have prev : ∀ i < x, q i = r i :=
    fun i l => best i (fun j k => h.2 j (by omega)) i (Nat.le_refl _)
  refine ⟨?_,prev⟩
  intro e
  exact fresh ⟨fun v => h.1 (e.trans v.symm), fun i l => (h.2 i l).symm.trans (prev i l)⟩

private theorem bitSplit (a b c d : Bool) (e : (a ^^ b) = (c ^^ d))
    (ne : ¬ (a = b ∧ a = c ∧ a = d)) :
    (a = b ∧ a ≠ c) ∨ (a = c ∧ a ≠ b) ∨ (a = d ∧ a ≠ b) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem shape {a b c d : Row} {x : Nat} (h : hit a b c d x)
    (ab : ¬ first id a b x) (ac : ¬ first id a c x) (ad : ¬ first id a d x)
    (bc : ¬ first id b c x) (bd : ¬ first id b d x) (cd : ¬ first id c d x) :
    ∃ z < x, simultaneous a b c d z ∨ simultaneous a c b d z ∨
      simultaneous a d b c z := by
  let same := fun i => a i = b i ∧ a i = c i ∧ a i = d i
  have nx : ¬ same x := by
    rintro ⟨u,v,w⟩
    apply h.1
    simp [diff,← u,← v,← w]
  obtain ⟨y,l,n,prev⟩ := least (p := fun i => ¬ same i) nx
  have allEq : ∀ i < y, same i := fun i k => Classical.byContradiction (prev i k)
  have strict : y < x := by
    by_cases e : y = x
    · subst y
      exact False.elim (nx ⟨Classical.byContradiction fun f => ab ⟨f,fun i k => (allEq i k).1⟩,
        Classical.byContradiction fun f => ac ⟨f,fun i k => (allEq i k).2.1⟩,
        Classical.byContradiction fun f => ad ⟨f,fun i k => (allEq i k).2.2⟩⟩)
    omega
  have through (r : Row) (e : a y = r y) (old : ∀ i < y, a i = r i) :
      ∀ i ≤ y, a i = r i := by
    intro i k
    by_cases t : i = y
    · exact t.symm ▸ e
    exact old i (by omega)
  rcases bitSplit (a y) (b y) (c y) (d y) (h.2 y strict) n with g|g|g
  · obtain ⟨z,k,w⟩ := later h g.2 (through b g.1 fun i u => (allEq i u).1) ab cd
    exact ⟨z,k,.inl w⟩
  · obtain ⟨z,k,w⟩ := later (regroup h) g.2 (through c g.1 fun i u => (allEq i u).2.1) ac bd
    exact ⟨z,k,.inr (.inl w)⟩
  · obtain ⟨z,k,w⟩ := later (regroup (reversePair h)) g.2
      (through d g.1 fun i u => (allEq i u).2.2) ad bc
    exact ⟨z,k,.inr (.inr w)⟩

end LinearMatroid.XorFour
