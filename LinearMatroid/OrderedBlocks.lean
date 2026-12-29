import Std

/-! Missing backwards proposals between separated groups of a matching.
The column side indexes partners, ordered from most to least threatening. -/
namespace LinearMatroid.OrderedBlocks

variable {R C : Type}

/-- t disjoint h-matchings with no earlier column adjacent to a later row.
The first index selects the group and the second selects its edge. -/
def Pattern (E : R → C → Prop) (t h : Nat) : Prop :=
  ∃ (r : Nat → Nat → R) (c : Nat → Nat → C),
    (∀ i a, i < t → a < h → E (r i a) (c i a)) ∧
    (∀ i j a b, i < t → j < t → a < h → b < h →
      (r i a = r j b ∨ c i a = c j b) → i = j ∧ a = b) ∧
    ∀ i j a b, i < j → j < t → a < h → b < h → ¬ E (r j b) (c i a)

/-- The surviving edge uses a partner in the first unmasked adjacent
bucket. Consequently an earlier unmasked partner cannot be adjacent. -/
theorem firstOnly (E : R → C → Prop) (masked : C → Prop) (bin : C → Nat)
    (r : R) (c : C) (i : Nat)
    (first : ∀ y, E r y → ¬ masked y → i ≤ bin y)
    (unsettled : bin c ≤ i) (y : C) (free : ¬ masked y) (old : bin y < bin c) :
    ¬ E r y := by
  intro e
  have := first y e free
  omega

/-- Take h edges, skip s-1, repeat. In the ordered matching, indices
separated by s cannot share a bucket. -/
theorem extract (E : R → C → Prop) (t h s m : Nat)
    (hs : 0 < s) (enough : t*(h+(s-1)) ≤ m)
    (r : Nat → R) (c : Nat → C) (bin : C → Nat)
    (edges : ∀ i, i < m → E (r i) (c i))
    (disjoint : ∀ i j, i < m → j < m → r i = r j ∨ c i = c j → i = j)
    (capacity : ∀ i j, i+s ≤ j → j < m → bin (c i) < bin (c j))
    (back : ∀ i j, i < m → j < m → bin (c i) < bin (c j) → ¬ E (r j) (c i)) :
    Pattern E t h := by
  let L := h+(s-1)
  have bound (i a : Nat) (hi : i < t) (ha : a < h) : i*L+a < m := by
    have u := Nat.mul_le_mul_right L hi
    rw [Nat.succ_mul] at u
    change t*L ≤ m at enough
    have : h ≤ L := by unfold L; omega
    omega
  have gap (i j a b : Nat) (lt : i < j) (ha : a < h) :
      i*L+a+s ≤ j*L+b := by
    have u := Nat.mul_le_mul_right L lt
    rw [Nat.succ_mul] at u
    have : L = h+(s-1) := rfl
    omega
  refine ⟨fun i a => r (i*L+a), fun i a => c (i*L+a),
    fun i a hi ha => edges _ (bound i a hi ha), ?_, ?_⟩
  · intro i j a b hi hj ha hb same
    have eq := disjoint _ _ (bound i a hi ha) (bound j b hj hb) same
    rcases Nat.lt_trichotomy i j with lt|e|gt
    · have := gap i j a b lt ha; omega
    · subst j; exact ⟨rfl,by omega⟩
    · have := gap j i b a gt hb; omega
  · intro i j a b lt hj ha hb
    exact back _ _ (bound i a (by omega) ha) (bound j b hj hb)
      (capacity _ _ (gap i j a b lt ha) (bound j b hj hb))

/-- d is inverse accuracy. N is the pilot size. U is the unresolved
target count and p the sum of two residual matching sizes. -/
theorem loss (d N c u p t h s : Nat) (pos : 0 < N) (big : 128*d*t*h ≤ N)
    (bins : 128*d*t*(s-1) ≤ N) (probes : 128*d*u ≤ 3*N+1+c)
    (matching : p ≤ 2*t*(h+(s-1))) :
    8*d*(u+p) ≤ N+c := by
  have := Nat.mul_le_mul_left (128*d) matching
  grind

/-- A good random pilot passes an observable lower-bound test. -/
theorem accept (N k l e : Nat) (good : N ≤ 4*k) (extend : k ≤ l+e)
    (loss : 8*e ≤ N+l) : N ≤ 10*l := by omega

theorem relative (d N c e : Nat) (accepts : N ≤ 10*c)
    (loss : 8*d*e ≤ N+c) : d*e ≤ 2*c := by grind

end LinearMatroid.OrderedBlocks
