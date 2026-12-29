import LinearMatroid.ReleaseScreen
import LinearMatroid.PathFilter

/-! One ordered pass over competitors. Keep both answers when a
threshold is skipped. Prefixes of the pass need not be price prefixes. -/
namespace LinearMatroid.OrderedRelease
open Classical LocalTimes
variable {α : Type}

def base (B T H : Mask α) (lt : α → α → Prop) (x : α) : Mask α :=
  fun z => (B z ∧ ¬ T z) ∨ H z ∨ (T z ∧ lt z x)

def covered (M : Rank α) (B T H V : Mask α) (lt : α → α → Prop) :=
  ∀ y, V y → spans M (base B T H lt y) y

theorem persist (M : Rank α) (B T H K : Mask α) (lt : α → α → Prop)
    (inc : Sub H K) (y : α) (h : spans M (base B T H lt y) y) :
    spans M (base B T K lt y) y :=
  fun gain => h (Rank.smaller (fun z e => e.imp id (Or.imp (inc z) id)) gain)

/-- A known negative or an addition to H covers the next key.
Guessed negatives instead stay out of V. -/
theorem extend (M : Rank α) (B T H K V : Mask α) (lt : α → α → Prop)
    (old : covered M B T H V lt) (inc : Sub H K) (y : α)
    (answer : K y ∨ spans M (base B T H lt y) y) :
    covered M B T K (add y V) lt := by
  rintro z (rfl|h)
  · rcases answer with mem|neg
    · have eq : add z (base B T K lt z) = base B T K lt z := by
        funext x
        apply propext
        exact ⟨fun e => e.elim (fun f => Or.inr (Or.inl (f.symm ▸ mem))) id, Or.inr⟩
      unfold spans
      rw [eq]
      omega
    · exact persist M B T H K lt inc _ neg
  · exact persist M B T H K lt inc _ (old z h)

/-- A genuine charge wins on insertion even in the larger release X. -/
theorem insertion (M : Rank α) (B T X H V : Mask α)
    (lt : α → α → Prop)
    (trans : ∀ a b c, lt a b → lt b c → lt a c)
    (xs : List α) (full : ∀ z, z ∈ xs) (sub : Sub T X) (rows : Sub X B)
    (old : covered M B T H V lt) (y : α)
    (charge : ¬spans M (base B T H lt y) y) :
    ¬spans M (base B X (fun z => V z ∧ lt z y) lt y) y := by
  intro lose
  apply charge
  apply through xs full lose
  intro z hz
  by_cases m : base B T H lt y z
  · exact TreeSpans.flat xs full (fun _ e => e) m rfl
  rcases hz with h|h|h
  · exact (m (.inl ⟨h.1,fun t => h.2 (sub z t)⟩)).elim
  · intro pos
    apply old z h.1
    apply Rank.smaller _ pos
    intro u e
    exact e.imp id (Or.imp id (fun p => ⟨p.1,trans u z y p.2 h.2⟩))
  · by_cases t : T z
    · exact (m (.inr (.inr ⟨t,h.2⟩))).elim
    · exact (m (.inl ⟨rows z h.1,t⟩)).elim

theorem branch (total hit skip next b : Nat)
    (bound : hit + skip ≤ total)
    (change : next ≤ 2*(total-hit-skip) + hit + 4*2^b*skip) :
    next + hit ≤ 2*total + 4*2^b*skip := by omega

theorem skipped (b unknown yes logCap logList : Nat)
    (mass : 2^(b*unknown) ≤ 2^logCap * 2^logList * 2^yes) :
    b*unknown ≤ logCap + logList + yes := by
  rw [← Nat.pow_add, ← Nat.pow_add] at mass
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp mass

/-- Charges listed in reverse scan order, over a fixed floor. -/
inductive Fresh (M : Rank α) (P : Mask α) : List α → Prop
  | nil : Fresh M P []
  | cons {x t} : Fresh M P t → ¬ spans M (fun z => P z ∨ z ∈ t) x →
      Fresh M P (x :: t)

/-- Drop extraneous charges even at an earlier price cut. -/
theorem strip (xs : List α) (full : ∀ x, x ∈ xs) {M : Rank α}
    {P Q : Mask α} {y : α} {t : List α} (fresh : Fresh M P t)
    (sub : Sub Q P) (big : spans M P y)
    (small : spans M (fun z => Q z ∨ z ∈ t) y) : spans M Q y := by
  induction fresh with
  | nil => simpa using small
  | @cons x t _ gain ih =>
    apply ih
    apply Classical.byContradiction
    intro bad
    have aux : spans M (add x (fun z => Q z ∨ z ∈ t)) y := by
      intro g
      apply small
      apply Rank.smaller _ g
      simp only [Sub, add, List.mem_cons]
      grind
    apply gain
    apply through xs full (PathFilter.exchange bad aux)
    rintro z (rfl|e)
    · exact fun g => big (Rank.smaller (fun _ h => Or.inl h) g)
    exact TreeSpans.flat xs full (fun _ h => h) (e.imp_left (sub z)) rfl

/-- h is the cheapest charge, b the unique paying outsider.
P and Q are row prefixes at h and y. The other charges are t. -/
theorem oneSeed (xs : List α) (full : ∀ x, x ∈ xs) {M : Rank α}
    {P Q : Mask α} {b h y : α} {t : List α}
    (chain : Sub P Q ∨ Sub Q P)
    (hit : ¬ spans M P h) (paid : spans M (add b P) h)
    (cover : spans M (add b Q) y)
    (fresh : Fresh M (add h P) t)
    (scan : spans M (fun z => add h Q z ∨ z ∈ t) y) :
    spans M (add h Q) y := by
  have aux : ∀ R, Sub P R → Sub Q R → spans M (add h R) y := by
    intro R i j
    apply through xs full cover
    rintro z (rfl|e)
    · exact fun g => PathFilter.exchange hit paid (Rank.smaller (fun z a => a.imp_right (i z)) g)
    exact TreeSpans.flat xs full (fun _ a => a) (.inr (j z e)) rfl
  rcases chain with i|i
  · exact aux Q i (fun _ a => a)
  exact strip xs full fresh (fun z a => a.imp_right (i z)) (aux P (fun _ a => a) i) scan

end LinearMatroid.OrderedRelease
