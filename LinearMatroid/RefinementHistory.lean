import LinearMatroid.InversionMatch

namespace LinearMatroid.RefinementHistory

def edge (i j : Nat) := ∃ e : Nat, i+j+2 = 2^e

structure Match (k : Nat) (f g : Nat → Nat) : Prop where
  lt : ∀ i, i < k → f i < k
  hit : ∀ i, i < k → edge i (f i)
  inv : ∀ i, i < k → g (f i) = i

def Both (k : Nat) (f g : Nat → Nat) := Match k f g ∧ Match k g f

theorem high {k i j e : Nat} (up : k < 2^e*2)
    (hi : 2^e ≤ i+1) (a : i < k) (b : j < k) (h : edge i j) :
    i+j+2 = 2^e*2 := by
  obtain ⟨d, hd⟩ := h
  rcases Nat.lt_trichotomy d (e+1) with l|eq|r
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show d ≤ e by omega)
    omega
  · rw [hd, eq, Nat.pow_succ]
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show e+1+1 ≤ d by omega)
    rw [Nat.pow_succ, Nat.pow_succ] at this
    omega

theorem forced {k e : Nat} {f g : Nat → Nat} (m : Both k f g)
    (up : k < 2^e*2) (i : Nat) (a : i < k)
    (tail : 2^e*2-1-k ≤ i) : i+f i+2 = 2^e*2 := by
  by_cases h : 2^e ≤ i+1
  · exact high up h a (m.1.lt i a) (m.1.hit i a)
  let j := 2^e*2-2-i
  have b : j < k := by unfold j; omega
  have hj := high up (show 2^e ≤ j+1 by unfold j; omega) b
    (m.2.lt j b) (m.2.hit j b)
  have eq : g j = i := by unfold j at *; omega
  have := m.2.inv j b
  rw [eq] at this
  omega

theorem smaller {k e : Nat} {f g : Nat → Nat} (m : Both k f g)
    (lo : 2^e ≤ k) (up : k < 2^e*2) : Match (2^e*2-1-k) f g := by
  have lt : 2^e*2-1-k ≤ k := by omega
  refine ⟨?_, fun i h => m.1.hit i (by omega), fun i h => m.1.inv i (by omega)⟩
  intro i h
  have a : i < k := by omega
  by_cases b : f i < 2^e*2-1-k
  · exact b
  have := forced (f := g) (g := f) ⟨m.2,m.1⟩ up (f i) (m.1.lt i a) (by omega)
  rw [m.1.inv i a] at this
  have := m.1.lt i a
  omega

theorem unique (k : Nat) (f g u v : Nat → Nat) (m : Both k f g)
    (q : Both k u v) (i : Nat) (a : i < k) : f i = u i := by
  have lo := Nat.log2_self_le (show k ≠ 0 by omega)
  have up : k < 2^k.log2*2 := by rw [← Nat.pow_succ]; exact Nat.lt_log2_self
  by_cases b : i < 2^k.log2*2-1-k
  · exact unique _ f g u v ⟨smaller m lo up, smaller ⟨m.2,m.1⟩ lo up⟩
      ⟨smaller q lo up, smaller ⟨q.2,q.1⟩ lo up⟩ i b
  have := forced m up i a (by omega)
  have := forced q up i a (by omega)
  omega
termination_by k
decreasing_by omega

theorem existsMatching (k : Nat) : ∃ f, Both k f f := by
  by_cases z : k = 0
  · subst k
    have m : Match 0 id id := ⟨by simp, by simp, by simp⟩
    exact ⟨id,m,m⟩
  have lo := Nat.log2_self_le z
  let t := 2^k.log2*2-1-k
  have up : k < 2^k.log2*2 := by rw [← Nat.pow_succ]; exact Nat.lt_log2_self
  have lt : t < k := by unfold t; omega
  obtain ⟨f,h⟩ := existsMatching t
  let g := fun i => if i < t then f i else 2^k.log2*2-2-i
  suffices m : Match k g g from ⟨g,m,m⟩
  have tail (i : Nat) (a : i < k) (b : ¬i < t) :
      t ≤ g i ∧ g i < k ∧ i+g i+2 = 2^k.log2*2 := by
    simp only [g,ite_eq_right b]
    unfold t at *
    omega
  constructor
  · intro i a
    by_cases b : i < t
    · simpa [g,b] using Nat.lt_trans (h.1.lt i b) lt
    exact (tail i a b).2.1
  · intro i a
    by_cases b : i < t
    · simpa [g,b] using h.1.hit i b
    exact ⟨k.log2+1, by rw [Nat.pow_succ]; exact (tail i a b).2.2⟩
  · intro i a
    by_cases b : i < t
    · simp [g,b,h.1.lt i b,h.1.inv i b]
    have q := tail i a b
    have := tail (g i) q.2.1 (by omega)
    omega
termination_by k

/-- The first a pairs originally contain max(0,a-b) winners. -/
theorem splitCost (a b : Nat) :
    (a - ((a+b) - 2*b)) = min a b := by omega

/-- A label can change again only after its path direction changes.
true means descent to the left. -/
def switches : Bool → List Bool → Nat
  | _, [] => 0
  | state, b::bs => (if state = b then 0 else 1) + switches b bs

def evolution : Bool → List (Bool × Bool) → Prop
  | _, [] => True
  | state, (dir,next)::t => (state = next ∨ next = dir) ∧ evolution next t

theorem runs (initial prev : Bool) (t : List (Bool × Bool))
    (h : evolution initial t) :
    switches initial (t.map Prod.snd) ≤
      (if initial = prev then 0 else 1) + switches prev (t.map Prod.fst) := by
  induction t generalizing initial prev with
  | nil => simp [switches]
  | cons x t ih =>
    obtain ⟨d,b⟩ := x
    simp only [evolution] at h
    specialize ih b d h.2
    simp only [List.map_cons,switches]
    split <;> split <;> split at ih <;> grind

end LinearMatroid.RefinementHistory
