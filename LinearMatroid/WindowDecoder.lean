import LinearMatroid.LocalOrder

/-! One suffix-minimum test per forecast. The true order can violate
any number of interval precedences involving omitted labels. -/
namespace LinearMatroid.WindowDecoder
open Classical LocalOrder
variable {α : Type}

def test (a b : α → Nat) (i : Nat) (t : List α) : Mask α :=
  fun y => b y < i ∨ (a y ≤ i ∧ y ∈ t)

def wins (M : Rank α) (a b : α → Nat) (x : α) (t : List α) (i : Nat) :=
  M.r (test a b i t) < M.r (add x (test a b i t))

theorem earlier {M : Rank α} {a b : α → Nat} {x : α} {t : List α} {i j : Nat}
    (le : i ≤ j) (w : wins M a b x t j) : wins M a b x t i := by
  refine Rank.smaller ?_ w
  intro y h
  unfold test at *
  grind

/-- i is the maximum start among x and the retained cheaper labels. -/
def slot (a : α → Nat) (A : Mask α) (x : α) (t : List α) (i : Nat) :=
  a x ≤ i ∧ (∀ y ∈ t, A y → a y ≤ i) ∧
    (∀ j, a x ≤ j → (∀ y ∈ t, A y → a y ≤ j) → i ≤ j)

theorem existsSlot (a : α → Nat) (A : Mask α) (x : α) (t : List α) :
    ∃ i, slot a A x t i := by
  induction t with
  | nil => exact ⟨a x,Nat.le_refl _,by simp,fun _ h _ => h⟩
  | cons y t ih =>
    obtain ⟨i,h,m,l⟩ := ih
    by_cases e : A y
    · refine ⟨max i (a y),by omega,?_,?_⟩
      · intro z hz az
        rcases List.mem_cons.mp hz with rfl|u
        · omega
        have := m z u az
        omega
      · intro j g f
        exact Nat.max_le.mpr ⟨l j g (fun z u => f z (by simp [u])),f y (by simp) e⟩
    · refine ⟨i,h,?_,fun j g f => l j g (fun z u => f z (by simp [u]))⟩
      intro z hz az
      exact m z ((List.mem_cons.mp hz).resolve_left (by grind)) az

def decode (a : α → Nat) (A : Mask α) (x : α) (t : List α) (k : Nat) :=
  a x ≤ k ∧ ∀ y ∈ t, A y → a y ≤ k

theorem threshold {a : α → Nat} {A : Mask α} {x : α} {t : List α} {i : Nat}
    (h : slot a A x t i) (k : Nat) : decode a A x t k ↔ i ≤ k := by
  exact ⟨fun d => h.2.2 k d.1 d.2,fun e => ⟨Nat.le_trans h.1 e,
    fun y u v => Nat.le_trans (h.2.1 y u v) e⟩⟩

/-- The actual slot only uses the retained prefix. Its local marginal
is bounded by the two extreme treatments of all omitted labels. -/
theorem bounds (a b : α → Nat) (A : Mask α)
    (x : α) (t : List α) (i : Nat) (h : slot a A x t i) (ax : A x)
    (after : ∀ z, A z → z ∉ t → a x ≤ b z)
    (ord : ∀ z, A z → z ∉ t → ∀ y ∈ t, A y → a y ≤ b z) :
    i ≤ b x ∨ x ∈ t := by
  by_cases hx : x ∈ t
  · exact Or.inr hx
  exact Or.inl (h.2.2 (b x) (after x ax hx) (ord x ax hx))

theorem bracket (M : Rank α) (a b : α → Nat) (A : Mask α)
    (x : α) (t : List α) (i : Nat) (h : slot a A x t i) (ax : A x)
    (after : ∀ z, A z → z ∉ t → a x ≤ b z)
    (ord : ∀ z, A z → z ∉ t → ∀ y ∈ t, A y → a y ≤ b z) :
    (lower M A x t → wins M a b x t i) ∧ (wins M a b x t i → upper M A x t) := by
  constructor
  · intro low
    refine Rank.smaller ?_ low.2
    intro z hz
    by_cases e : A z
    · right
      refine ⟨?_,e⟩
      apply Classical.byContradiction; intro n
      have := h.2.2 (b z) (after z e n) (ord z e n)
      unfold test at hz
      grind
    exact Or.inl e
  · exact fun w => ⟨ax,Rank.smaller (fun y u => Or.inr ⟨h.2.1 y u.1 u.2,u.1⟩) w⟩

theorem errors (M : Rank α) (A : Mask α) (actual forecast : α → List α → Prop)
    (xs : List α) (full : ∀ x, x ∈ xs)
    (ok : ∀ x t, (∃ u, xs = u ++ x::t) → A x →
      (lower M A x t → actual x t) ∧ (actual x t → upper M A x t)) :
    tally (fun x t => A x ∧ ¬ (forecast x t ↔ takeItem M allItems x t)) xs +
      M.r allItems ≤
    tally (fun x t => A x ∧ ¬ (forecast x t ↔ actual x t)) xs +
      M.r A + M.r (fun y => ¬ A y) := by
  have eq := width M A xs full
  dsimp only at eq
  rw [Nat.add_assoc _ (M.r A),← eq,← Nat.add_assoc]
  apply Nat.add_le_add_right
  clear eq full
  induction xs with
  | nil => simp [tally]
  | cons x t ih =>
    have h := ok x t ⟨[],rfl⟩
    have g := sandwich M A x t
    specialize ih (fun z v w => ok z v (by
      obtain ⟨u,rfl⟩ := w
      exact ⟨x::u,rfl⟩))
    simp only [tally]
    grind

/-- Completed windows have unborn coloops and expired loops. -/
def live (M : Rank α) (a b : α → Nat) (x : α) (t : List α) (i : Nat) :=
  i < a x ∨ (i ≤ b x ∧ wins M a b x t i)

theorem history {M : Rank α} {a b : α → Nat} {x : α} {t : List α} {i j : Nat}
    (le : i ≤ j) (w : live M a b x t j) : live M a b x t i := by
  rcases w with h|⟨h,g⟩
  · exact .inl (by omega)
  exact .inr ⟨by omega,earlier le g⟩

/-- Rank loss increases under inclusion, so a restriction which
changes on a subset pays at least one at its full set. -/
theorem strict (a b c d : Nat) (change : b < a) (inc : a + d ≤ b + c) :
    d + 1 ≤ c := by omega

/-- Each unit of tracked rank pays for two sets of k-1 pieces.
A merge spends one unit of block count. -/
theorem step (k r r' m m' c u v : Nat)
    (rank : r' + c ≤ r) (pieces : u ≤ (k-1)*c)
    (blocks : m' + c + v ≤ m + u) :
    (u+v) + m' + 2*(k-1)*r' ≤ m + 2*(k-1)*r := by
  have h := Nat.mul_le_mul_left (2*(k-1)) rank
  rw [Nat.mul_add, Nat.mul_assoc 2 (k-1) c] at h
  omega

theorem budget (k : Nat) (r m cost : Nat → Nat)
    (pay : ∀ i, cost i + m (i+1) + 2*(k-1)*r (i+1) ≤ m i + 2*(k-1)*r i)
    (d : Nat) :
    ((List.range d).map cost).sum + m d + 2*(k-1)*r d ≤ m 0 + 2*(k-1)*r 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    have := pay d
    omega

end LinearMatroid.WindowDecoder
