import LinearMatroid.TriangleFilter
import LinearMatroid.Rival

/-! Effective partners, interval paths and the cost of one-sided filtering. -/
namespace LinearMatroid.PathFilter
open LocalTimes TreeSpans
variable {α : Type} {M : Rank α}

theorem exchange {X : Mask α} {b x : α}
    (needed : ¬ spans M X x) (support : spans M (add b X) x) :
    spans M (add x X) b := by
  unfold spans at *
  rw [Rival.swap b x]
  have := M.step b X
  omega

/-- Substitute the earlier challenger into a later support. -/
theorem reduce (xs : List α) (full : ∀ x, x ∈ xs) {X Y : Mask α} {b x y : α}
    (needed : ¬ spans M X x) (support : spans M (add b X) x)
    (later : spans M (add b Y) y) :
    spans M (add x (fun z => X z ∨ Y z)) y := by
  apply through xs full later
  rintro z (rfl|h)
  · intro g
    apply exchange needed support
    exact Rank.smaller (fun _ e => e.imp_right Or.inl) g
  exact flat xs full (fun _ h => h) (.inr (.inr h)) rfl

structure Edge (α : Type) where
  row : α
  col : α
  start : Nat
  stop : Nat

def fits (e : Edge α) (cut : Nat) := e.start ≤ cut ∧ cut ≤ e.stop

/-- Pool indices count the pruning rounds. Used labels refer to the
original basis, even when the same label has several copies. -/
def Extend (pool : Nat → Edge α → Prop) (cap : Nat) :=
  ∀ n e, pool (n+1) e → ∀ used : List α, used.length ≤ cap →
    (∃ f, pool n f ∧ f.row = e.row ∧ f.col ∉ used ∧
      f.start = e.start ∧ e.stop ≤ f.stop) ∧
    (∃ f, pool n f ∧ f.col = e.col ∧ f.row ∉ used ∧
      f.stop = e.stop ∧ f.start ≤ e.start)

inductive Trace (pool : Nat → Edge α → Prop) (cut : Nat) :
    Nat → Edge α → Bool → List α → Prop
  | done {e side used} : pool 0 e → fits e cut → Trace pool cut 0 e side used
  | atRow {n e f used} : pool (n+1) e → fits e cut →
      f.row = e.row → f.col ∉ used →
      Trace pool cut n f false (f.col::used) → Trace pool cut (n+1) e true used
  | atCol {n e f used} : pool (n+1) e → fits e cut →
      f.col = e.col → f.row ∉ used →
      Trace pool cut n f true (f.row::used) → Trace pool cut (n+1) e false used

theorem trace {pool : Nat → Edge α → Prop} {cut cap : Nat}
    (ext : Extend pool cap) (n : Nat) (e : Edge α) (side : Bool) (used : List α)
    (mem : pool n e) (ok : fits e cut) (room : used.length+n ≤ cap+1) :
    Trace pool cut n e side used := by
  induction n generalizing e side used with
  | zero => exact .done mem ok
  | succ n ih =>
    obtain ⟨r,c⟩ := ext n e mem used (by omega)
    unfold fits at ok
    cases side with
    | true =>
      obtain ⟨f,h,a,b,l,u⟩ := r
      exact .atRow mem ok a b (ih f false _ h (by unfold fits; omega) (by simp; omega))
    | false =>
      obtain ⟨f,h,a,b,l,u⟩ := c
      exact .atCol mem ok a b (ih f true _ h (by unfold fits; omega) (by simp; omega))

theorem pack (m H chunks trim colors good len paths : Nat)
    (split : H*chunks ≤ 4*m)
    (room : 8*colors*trim ≤ H) (colour : m ≤ colors*good)
    (maximal : good ≤ len*paths + trim*chunks) :
    m ≤ 2*colors*(len*paths) := by
  have a := Nat.mul_le_mul_right chunks room
  have b := Nat.mul_le_mul_left colors maximal
  rw [Nat.mul_add] at b
  rw [Nat.mul_assoc, Nat.mul_assoc] at a
  rw [Nat.mul_assoc]
  omega

theorem children (n r a z s D : Nat) (rank : D*r ≤ n)
    (sample : 8*a ≤ n + 8*r) (miss : 32*z ≤ 5*n)
    (small : 32*(2*r+s) ≤ D*r) :
    3*(a+r+z+s) ≤ n := by omega

theorem dense (n D r h z w f : Nat)
    (rank : n ≤ D*r) (few : 16*D*f*(D+1)*h ≤ n)
    (final : r ≤ w+h) (growth : w ≤ f*(D*h+z)) (pos : 1 ≤ f) :
    n ≤ 2*D*f*z := by
  have a := Nat.mul_le_mul_left D final
  have b := Nat.mul_le_mul_left D growth
  have c := Nat.mul_le_mul_right (D*h) pos
  grind

/-- The two endpoint labels with the representatives between them.
Each vertex provides a hyperplane containing all but an adjacent pair. -/
def prefixSet (f : Nat → α) (j : Nat) : Mask α := fun x => ∃ i < j, f i = x
def omitAt (f : Nat → α) (k j : Nat) : Mask α :=
  fun x => ∃ i ≤ k, i ≠ j ∧ f i = x

theorem pathCircuit (f : Nat → α) (k : Nat)
    (sep : ∀ i < k, ∃ H : Mask α,
      (∀ j ≤ k, j ≠ i → j ≠ i+1 → H (f j)) ∧
      M.r H < M.r (add (f i) H) ∧ M.r H < M.r (add (f (i+1)) H))
    (cap : M.r (prefixSet f (k+1)) ≤ k) :
    M.r (prefixSet f (k+1)) = k ∧ ∀ i ≤ k, M.r (omitAt f k i) = k := by
  have pre (j : Nat) (h : j ≤ k) : M.r (prefixSet f j) = j := by
    induction j with
    | zero =>
      rw [show prefixSet f 0 = fun _ => False by funext x; simp [prefixSet], M.zero]
    | succ i ih =>
      obtain ⟨H,sub,g,_⟩ := sep i h
      have step := Rank.smaller (A := prefixSet f i) (by
        rintro _ ⟨t,ht,rfl⟩
        exact sub t (by omega) (by omega) (by omega)) g
      have eq : prefixSet f (i+1) = add (f i) (prefixSet f i) := by
        funext x
        apply propext
        constructor
        · rintro ⟨t,ht,rfl⟩
          by_cases e : t = i
          · exact .inl (by rw [e])
          exact .inr ⟨t,by omega,rfl⟩
        · rintro (rfl|⟨t,ht,rfl⟩)
          · exact ⟨i,by omega,rfl⟩
          exact ⟨t,by omega,rfl⟩
      rw [eq]
      have := M.step (f i) (prefixSet f i)
      specialize ih (by omega)
      omega
  have last : M.r (omitAt f k k) = k := by
    rw [show omitAt f k k = prefixSet f k by
      funext x; unfold omitAt prefixSet; grind]
    exact pre k (Nat.le_refl _)
  have same (i : Nat) (h : i < k) : M.r (omitAt f k i) = M.r (omitAt f k (i+1)) := by
    obtain ⟨H,sub,g,g'⟩ := sep i h
    let B : Mask α := fun x => ∃ j ≤ k, j ≠ i ∧ j ≠ i+1 ∧ f j = x
    have incl : Sub B H := by
      rintro _ ⟨j,a,b,c,rfl⟩
      exact sub j a b c
    have e : omitAt f k i = add (f (i+1)) B := by
      funext x; unfold omitAt add B; grind
    have d : omitAt f k (i+1) = add (f i) B := by
      funext x; unfold omitAt add B; grind
    rw [e,d]
    have := Rank.smaller incl g
    have := Rank.smaller incl g'
    have := M.step (f i) B
    have := M.step (f (i+1)) B
    omega
  constructor
  · have eq : prefixSet f (k+1) = add (f k) (prefixSet f k) := by
      funext x; unfold prefixSet add; grind
    rw [eq] at cap ⊢
    have := M.step (f k) (prefixSet f k)
    have := pre k (Nat.le_refl _)
    omega
  · intro i hi
    generalize e : k - i = d
    induction d generalizing i with
    | zero =>
      rw [show i = k by omega]
      exact last
    | succ d ih => exact (same i (by omega)).trans (ih (i+1) (by omega) (by omega))

end LinearMatroid.PathFilter
