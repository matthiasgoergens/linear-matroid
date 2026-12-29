import LinearMatroid.SignedSplits

namespace LinearMatroid.PacketEnergy

def Ix : Nat → Type
  | 0 => Unit
  | d+1 => Bool × Ix d

/-- Paired routing. Each pair sends one column to the low list and the
other to the high list. Each list can route independently after that. -/
def Route : Nat → Type
  | 0 => Unit
  | d+1 => (Ix d → Bool) × Route d × Route d

def chosen : (d : Nat) → Route d → Nat → Ix d → Prop
  | 0, _, k, _ => 0 < k
  | d+1, r, k, (side,i) =>
    if side = r.1 i then chosen d r.2.1 k i
    else chosen d r.2.2 (k - 2^d) i

/-- The top rows act on pair sums and the bottom rows on second columns. -/
def zeroRows : (d : Nat) → Nat → (Ix d → Bool) → Prop
  | 0, k, x => 0 < k → x () = false
  | d+1, k, x =>
    zeroRows d k (fun i => x (false,i) ^^ x (true,i)) ∧
    zeroRows d (k - 2^d) (fun i => x (true,i))

theorem empty (d : Nat) (r : Route d) (i : Ix d) : ¬ chosen d r 0 i := by
  induction d with
  | zero => simp [chosen]
  | succ d ih =>
    rcases i with ⟨b,i⟩
    simp [chosen,ih]

/-- No nonempty binary dependence of columns in the selected prefix
vanishes in the first k rows, including k at or beyond the full size. -/
theorem independent (d : Nat) (r : Route d) (k : Nat) (x : Ix d → Bool)
    (supp : ∀ i, x i = true → chosen d r k i) (van : zeroRows d k x) :
    ∀ i, x i = false := by
  induction d generalizing k with
  | zero =>
    intro i
    cases i
    simp only [chosen,zeroRows] at supp van
    specialize supp ()
    grind
  | succ d ih =>
    rw [zeroRows] at van
    by_cases small : k ≤ 2^d
    · have first (b : Bool) (i : Ix d) (h : x (b,i) = true) :
          b = r.1 i ∧ chosen d r.2.1 k i := by
        have h' := supp (b,i) h
        rw [chosen,Nat.sub_eq_zero_of_le small] at h'
        split at h'
        · exact ⟨by assumption,h'⟩
        · exact False.elim (empty _ _ _ h')
      have sum := ih r.2.1 k (fun i => x (false,i) ^^ x (true,i)) (by
        intro i h
        cases a : x (false,i) <;> cases b : x (true,i) <;> simp [a,b] at h
        · exact (first true i b).2
        · exact (first false i a).2) van.1
      rintro ⟨b,i⟩
      specialize sum i
      have u := first false i
      have v := first true i
      cases b <;> grind
    · have full (j : Nat) (hj : 2^j ≤ k) (ρ : Route j) (i : Ix j) :
          chosen j ρ k i := by
        clear ih van supp small
        induction j generalizing k with
        | zero => simp [chosen]; omega
        | succ j step =>
          rcases i with ⟨b,i⟩
          rw [Nat.pow_succ] at hj
          rw [chosen]
          split <;> apply step <;> omega
      have sum := ih r.2.1 k _ (fun i _ => full d (by omega) _ i) van.1
      have bottom := ih r.2.2 (k - 2^d) (fun i => x (true,i)) (by
        intro i h
        have u := sum i
        have v : x (false,i) = true := by grind
        have p := supp (true,i) h
        have q := supp (false,i) v
        rw [chosen] at p q
        cases a : r.1 i <;> simp [a] at p q <;> assumption) van.2
      rintro ⟨b,i⟩
      specialize sum i
      specialize bottom i
      cases b <;> grind

end LinearMatroid.PacketEnergy

namespace LinearMatroid.PacketEnergy

/-- For one surviving label the comparison increments are fair half
steps with a predictable choice of sign. The signed split drift ends
at the negative of the walk because the endpoint bits agree. -/
def meanSquare : Nat → Rat → Rat
  | 0, x => x*x
  | d+1, x => (meanSquare d (x+1/2) + meanSquare d (x-1/2))/2

theorem walk (d : Nat) (x : Rat) : meanSquare d x = x*x + (d:Rat)/4 := by
  induction d generalizing x with
  | zero => simp [meanSquare]; grind
  | succ d ih =>
    rw [meanSquare, ih, ih, Rat.natCast_add]
    grind

theorem profitable (c r : Rat) (cost : 0 ≤ c) (rate : 4000 ≤ r) :
    2*c ≤ r * (c/2)/1000 := by
  have := Rat.mul_nonneg cost (show 0 ≤ r-4000 by grind)
  grind

end LinearMatroid.PacketEnergy
