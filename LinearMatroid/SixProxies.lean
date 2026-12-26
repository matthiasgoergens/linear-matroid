import LinearMatroid.UnionObstruction

/-! Six prefix probes of a fixed proxy and the adaptive choice charge. -/
namespace LinearMatroid.SixProxies

structure Profile where
  a : Nat
  b : Nat
  ab : Nat
  ac : Nat
  ad : Nat
  bc : Nat
  bd : Nat
  cd : Nat
  abc : Nat
  abd : Nat
  total : Nat

def forbidden (r : Profile) :=
  r.a = 2 ∧ r.b = 2 ∧ r.ab = 3 ∧ r.ac = 3 ∧ r.ad = 3 ∧
  r.bc = 3 ∧ r.bd = 3 ∧ r.cd = 4 ∧ r.abc = 4 ∧ r.abd = 4 ∧ r.total = 4

/-- Lower bounds from prefix ranks in six orders of the four legs. -/
def test (r : Profile) (i : Fin 6) : Prop :=
  match i.val with
  | 0 => r.a = 2 ∧ r.ab = 3 ∧ r.abc = 4
  | 1 => r.ac = 3
  | 2 => r.ad = 3 ∧ r.abd = 4
  | 3 => r.b = 2 ∧ r.bc = 3
  | 4 => r.bd = 3
  | _ => r.cd = 4

theorem detect (r : Profile) (h : ¬ forbidden r) (total : r.total = 4) :
    ∃ i, ¬ test r i := by
  apply Classical.byContradiction; intro bad
  have ok (i : Fin 6) : test r i := Classical.byContradiction fun n => bad ⟨i,n⟩
  have a : r.a = 2 ∧ r.ab = 3 ∧ r.abc = 4 := ok 0
  have b : r.ad = 3 ∧ r.abd = 4 := ok 2
  have c : r.b = 2 ∧ r.bc = 3 := ok 3
  exact h ⟨a.1,c.1,a.2.1,ok 1,b.1,c.2,ok 4,ok 5,a.2.2,b.2,total⟩

def six (f : Fin 6 → Nat) := f 0 + f 1 + f 2 + f 3 + f 4 + f 5

theorem single (f : Fin 6 → Nat) (i : Fin 6) : f i ≤ six f := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
    revert i; decide
  unfold six
  rcases this with h|h|h|h|h|h <;> rw [h] <;> omega

/-- Freeze all other blocks and the coins. If one order avoids a local
probe then all six use its proxy profile. -/
theorem line (r : Fin 6 → Profile) (err probes : Fin 6 → Nat)
    (excluded : ∀ i, ¬ forbidden (r i))
    (stable : ∀ i, probes i = 0 → ∀ j, r j = r i)
    (different : ∀ i, (r i).total ≠ 4 → 1 ≤ err i)
    (mismatch : ∀ i, (r i).total = 4 → ¬ test (r i) i → 2 ≤ err i) :
    6 ≤ 3 * six err + six probes := by
  by_cases e : ∃ i, probes i = 0
  · obtain ⟨i,hi⟩ := e
    by_cases h : (r i).total = 4
    · obtain ⟨j,hj⟩ := detect _ (excluded i) h
      have := mismatch j (by rw [stable i hi j]; exact h)
        (by rw [stable i hi j]; exact hj)
      have := single err j
      omega
    · have d (j) := different j (by rw [stable i hi j]; exact h)
      have := d 0; have := d 1; have := d 2
      unfold six; omega
  · have k (i) : probes i ≠ 0 := fun h => e ⟨i,h⟩
    have := k 0; have := k 1; have := k 2
    have := k 3; have := k 4; have := k 5
    unfold six; omega

end LinearMatroid.SixProxies
