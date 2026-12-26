import LinearMatroid.Cover

/-! The counting parts of CYCLIC_FLATS.md, sections 1 and 2.

Formalised:

* `gapSum_eq`, `gapSum_ge`: `Σ_{i=0}^{g} min(i, g − i) = ⌊g²/4⌋`.
* `chain_ge`: for sizes `0 < c₁ < … < c_k = m` and a function `d` that
  at every `p` is at least the distance from `p` to some size of the
  chain, `Σ_p d p ≥ Σ_i ⌊g_i²/4⌋` over the gaps `g_i`.
* `symmDiff_le`, `card_dist_le`: the set-theoretic half of the lemma
  `|A Δ Z| ≤ s(A)`. Sets are masks, sizes are taken inside a ground
  list `xs`.
* `pivot_sum_ge`: the lower bound of Theorem 2 from these two.
* `block_sum_le`: the arithmetic of the converse, `Σ_p s p ≤ Σ_i g_i²`.

Not formalised: there is no matroid, closure, circuit, loop, coloop or
cyclic flat here. That `A` minus the coloops of `M|A` lies in `Z(A)`,
that `Z(A) ∖ A` consists of loops of `M/A`, that the sizes `|Z(A_p)|`
are the sizes of a chain of cyclic flats from `∅` to `E`, and (for the
converse) that a cut inside a block of size `g` settles at most `g`
labels, all enter as hypotheses. The minimum over chains in Theorem 2
is not taken: the bounds are stated for one given list of sizes. -/
namespace LinearMatroid.CyclicGap
open Classical
variable {α : Type}

/-- `Σ_{i<n} f i`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumTo f n + f n

theorem sumTo_le {f h : Nat → Nat} {n : Nat} (le : ∀ i, i < n → f i ≤ h i) :
    sumTo f n ≤ sumTo h n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := ih (fun i m => le i (by omega))
    have := le n (by omega)
    simp only [sumTo]; omega

theorem sumTo_add (f : Nat → Nat) (a n : Nat) :
    sumTo f (a + n) = sumTo f a + sumTo (fun i => f (a + i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : a + (n + 1) = (a + n) + 1 := by omega
    rw [e]
    simp only [sumTo]; omega

theorem sumTo_mono (f : Nat → Nat) {n k : Nat} (h : n ≤ k) :
    sumTo f n ≤ sumTo f k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sumTo_add]; omega

theorem sumTo_shift {f h : Nat → Nat} {n : Nat} (e : ∀ i, i < n → h i = f i + 1) :
    sumTo h n = sumTo f n + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := ih (fun i m => e i (by omega))
    have := e n (by omega)
    simp only [sumTo]; omega

theorem sumTo_le_const {f : Nat → Nat} {n c : Nat} (le : ∀ i, i < n → f i ≤ c) :
    sumTo f n ≤ n * c := by
  induction n with
  | zero => simp only [sumTo]; omega
  | succ n ih =>
    have := ih (fun i m => le i (by omega))
    have := le n (by omega)
    simp only [sumTo,Nat.succ_mul]; omega

/-! ### One gap -/

/-- `Σ_{i=0}^{g} min(i, g − i)`: what the cuts inside a gap of length
`g` pay when each pays its distance to the nearer end. -/
def gapSum (g : Nat) : Nat := sumTo (fun i => min i (g - i)) (g + 1)

theorem gapSum_step (g : Nat) : gapSum (g + 2) = gapSum g + (g + 1) := by
  have s := sumTo_shift (f := fun i => min i (g - i))
    (h := fun i => min (1 + i) (g + 2 - (1 + i))) (n := g + 1) (by intro i m; omega)
  have b := sumTo_add (fun i => min i (g + 2 - i)) 1 (g + 1)
  have e : 1 + (g + 1) = g + 2 := by omega
  rw [e,s] at b
  have one : sumTo (fun i => min i (g + 2 - i)) 1 = 0 := by simp [sumTo]
  show sumTo (fun i => min i (g + 2 - i)) (g + 2) + min (g + 2) (g + 2 - (g + 2)) =
    sumTo (fun i => min i (g - i)) (g + 1) + (g + 1)
  omega

/-- The gap sum is exactly `⌊g²/4⌋`. -/
theorem gapSum_eq (g : Nat) : 4 * gapSum g + g % 2 = g * g := by
  have both : ∀ g, (4 * gapSum g + g % 2 = g * g) ∧
      (4 * gapSum (g + 1) + (g + 1) % 2 = (g + 1) * (g + 1)) := by
    intro g
    induction g with
    | zero => simp [gapSum,sumTo]
    | succ g ih =>
      refine ⟨ih.2,?_⟩
      have sq : (g + 1 + 1) * (g + 1 + 1) = g * g + 4 * g + 4 := by
        simp only [Nat.add_mul,Nat.mul_add]; omega
      have := gapSum_step g
      have := ih.1
      rw [sq,show g + 1 + 1 = g + 2 from rfl]
      omega
  exact (both g).1

theorem gapSum_ge (g : Nat) : g * g / 4 ≤ gapSum g := by
  have := gapSum_eq g
  omega

theorem gapSum_floor (g : Nat) : gapSum g = g * g / 4 := by
  have := gapSum_eq g
  omega

/-- A function that on `[a, b)` is at least the distance to the nearer
end sums to at least `⌊(b − a)²/4⌋` there. -/
theorem gap_ge (d : Nat → Nat) (a b : Nat) (ab : a ≤ b)
    (near : ∀ p, a ≤ p → p < b → min (p - a) (b - p) ≤ d p) :
    (b - a) * (b - a) / 4 + sumTo d a ≤ sumTo d b := by
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le ab
  have le : sumTo (fun i => min i (g - i)) g ≤ sumTo (fun i => d (a + i)) g := by
    apply sumTo_le
    intro i m
    have := near (a + i) (by omega) (by omega)
    show min i (g - i) ≤ d (a + i)
    omega
  have e := gapSum_eq g
  simp only [gapSum,sumTo] at e
  rw [sumTo_add,Nat.add_sub_cancel_left]
  omega

/-! ### A chain of sizes -/

/-- `a < c₁ < c₂ < …` for `cs = [c₁, c₂, …]`. -/
def Chain : Nat → List Nat → Prop
  | _, [] => True
  | a, b :: t => a < b ∧ Chain b t

/-- The last size of the chain `a :: cs`. -/
def last : Nat → List Nat → Nat
  | a, [] => a
  | _, b :: t => last b t

/-- `Σ ⌊g²/4⌋` over the gaps of the chain `a :: cs`. -/
def gapCost : Nat → List Nat → Nat
  | _, [] => 0
  | a, b :: t => (b - a) * (b - a) / 4 + gapCost b t

/-- `Σ g²` over the gaps of the chain `a :: cs`. -/
def gapSq : Nat → List Nat → Nat
  | _, [] => 0
  | a, b :: t => (b - a) * (b - a) + gapSq b t

theorem chain_lt {a : Nat} {cs : List Nat} (ch : Chain a cs) :
    ∀ c ∈ cs, a < c := by
  induction cs generalizing a with
  | nil => intro c m; simp at m
  | cons b t ih =>
    intro c m
    rcases List.mem_cons.mp m with e | m
    · subst e; exact ch.1
    · have := ih ch.2 c m
      have := ch.1
      omega

theorem le_last {a : Nat} {cs : List Nat} (ch : Chain a cs) : a ≤ last a cs := by
  induction cs generalizing a with
  | nil => exact Nat.le_refl _
  | cons b t ih =>
    have := ih ch.2
    have := ch.1
    simp only [last]; omega

/-- The chain bound on `[a, last)`. A size `c ≤ a` stands for the sizes
before the chain's start. -/
theorem chain_ge_from (d : Nat → Nat) (a : Nat) (cs : List Nat) (ch : Chain a cs)
    (near : ∀ p, a ≤ p → p < last a cs →
      ∃ c, (c ≤ a ∨ c ∈ cs) ∧ p - c ≤ d p ∧ c - p ≤ d p) :
    gapCost a cs + sumTo d a ≤ sumTo d (last a cs) := by
  induction cs generalizing a with
  | nil => simp only [gapCost,last]; omega
  | cons b t ih =>
    have bl := le_last ch.2
    have ab := ch.1
    simp only [last] at near
    have tail := ih b ch.2 (by
      intro p bp pl
      obtain ⟨c,m,h⟩ := near p (by omega) pl
      refine ⟨c,?_,h⟩
      rcases m with m | m
      · exact Or.inl (by omega)
      · rcases List.mem_cons.mp m with e | m
        · exact Or.inl (by omega)
        · exact Or.inr m)
    have head := gap_ge d a b (by omega) (by
      intro p ap pb
      obtain ⟨c,m,h⟩ := near p ap (by omega)
      rcases m with m | m
      · omega
      · rcases List.mem_cons.mp m with e | m
        · omega
        · have := chain_lt ch.2 c m
          omega)
    simp only [gapCost,last]
    omega

/-- CYCLIC_FLATS Theorem 2, counting kernel. For sizes
`0 < c₁ < … < c_k = m` and `d` with `d p ≥ |p − c|` for some size `c`
of the chain (zero included), `Σ_{p<m} d p ≥ Σ_i ⌊g_i²/4⌋`. -/
theorem chain_ge (d : Nat → Nat) (cs : List Nat) (ch : Chain 0 cs)
    (near : ∀ p, p < last 0 cs →
      ∃ c, (c = 0 ∨ c ∈ cs) ∧ p - c ≤ d p ∧ c - p ≤ d p) :
    gapCost 0 cs ≤ sumTo d (last 0 cs) := by
  have := chain_ge_from d 0 cs ch (by
    intro p _ pl
    obtain ⟨c,m,h⟩ := near p pl
    refine ⟨c,?_,h⟩
    rcases m with m | m
    · exact Or.inl (by omega)
    · exact Or.inr m)
  simp only [sumTo] at this
  omega

/-- The same with the sum taken over `p = 0, …, m`. -/
theorem chain_ge_closed (d : Nat → Nat) (cs : List Nat) (ch : Chain 0 cs)
    (near : ∀ p, p ≤ last 0 cs →
      ∃ c, (c = 0 ∨ c ∈ cs) ∧ p - c ≤ d p ∧ c - p ≤ d p) :
    gapCost 0 cs ≤ sumTo d (last 0 cs + 1) :=
  Nat.le_trans (chain_ge d cs ch (fun p pl => near p (by omega)))
    (sumTo_mono d (by omega))

/-! ### Sets near a cyclic flat -/

theorem size_mono {P Q : Mask α} (sub : Sub P Q) (xs : List α) :
    sizeOfMask P xs ≤ sizeOfMask Q xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have pq := sub x
    simp only [sizeOfMask,tally] at ih ⊢
    by_cases p : P x <;> by_cases q : Q x <;> simp only [p,q,ite_true,ite_false] <;>
      first | omega | exact absurd (pq p) q

theorem size_split (A Z : Mask α) (xs : List α) :
    sizeOfMask A xs ≤ sizeOfMask Z xs + sizeOfMask (fun x => A x ∧ ¬ Z x) xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    simp only [sizeOfMask,tally] at ih ⊢
    by_cases p : A x <;> by_cases q : Z x <;>
      simp only [p,q,ite_true,ite_false,and_self,and_false,false_and,not_true_eq_false,
        not_false_eq_true] <;> omega

/-- CYCLIC_FLATS §1, set-theoretic half: `|A Δ Z| ≤ s(A)`. Here `C`
stands for the coloops of `M|A` and `L` for the loops of `M/A`; the
matroid facts are the hypotheses `A ∖ C ⊆ Z` and `Z ∖ A ⊆ L`. (That
`C ⊆ A` and that `L` avoids `A` is not needed.) -/
theorem symmDiff_le (A Z C L : Mask α) (xs : List α)
    (cyc : ∀ x, A x → ¬ C x → Z x) (cl : ∀ x, Z x → ¬ A x → L x) :
    sizeOfMask (fun x => A x ∧ ¬ Z x) xs + sizeOfMask (fun x => Z x ∧ ¬ A x) xs ≤
      sizeOfMask C xs + sizeOfMask L xs := by
  have a : sizeOfMask (fun x => A x ∧ ¬ Z x) xs ≤ sizeOfMask C xs :=
    size_mono (fun x h => Classical.byContradiction fun n => h.2 (cyc x h.1 n)) xs
  have b : sizeOfMask (fun x => Z x ∧ ¬ A x) xs ≤ sizeOfMask L xs :=
    size_mono (fun x h => cl x h.1 h.2) xs
  omega

/-- The sizes of two sets differ by at most the size of their symmetric
difference. -/
theorem card_dist_symm (A Z : Mask α) (xs : List α) :
    sizeOfMask A xs - sizeOfMask Z xs ≤
        sizeOfMask (fun x => A x ∧ ¬ Z x) xs + sizeOfMask (fun x => Z x ∧ ¬ A x) xs ∧
      sizeOfMask Z xs - sizeOfMask A xs ≤
        sizeOfMask (fun x => A x ∧ ¬ Z x) xs + sizeOfMask (fun x => Z x ∧ ¬ A x) xs := by
  have := size_split A Z xs
  have := size_split Z A xs
  omega

/-- `| |A| − |Z| | ≤ s(A)`. -/
theorem card_dist_le (A Z C L : Mask α) (xs : List α)
    (cyc : ∀ x, A x → ¬ C x → Z x) (cl : ∀ x, Z x → ¬ A x → L x) :
    sizeOfMask A xs - sizeOfMask Z xs ≤ sizeOfMask C xs + sizeOfMask L xs ∧
      sizeOfMask Z xs - sizeOfMask A xs ≤ sizeOfMask C xs + sizeOfMask L xs := by
  have := symmDiff_le A Z C L xs cyc cl
  have := card_dist_symm A Z xs
  omega

/-! ### Theorem 2 -/

/-- Lower bound of Theorem 2 from symmetric differences: if every
prefix `A p` of size `p` is within `s p` of a set `Z p` whose size
occurs in the chain, then `Σ_{p=0}^{m} s p ≥ Σ_i ⌊g_i²/4⌋`. -/
theorem pivot_sum_ge_symm (xs : List α) (cs : List Nat) (ch : Chain 0 cs)
    (A Z : Nat → Mask α) (s : Nat → Nat)
    (card : ∀ p, p ≤ last 0 cs → sizeOfMask (A p) xs = p)
    (flat : ∀ p, p ≤ last 0 cs → sizeOfMask (Z p) xs = 0 ∨ sizeOfMask (Z p) xs ∈ cs)
    (close : ∀ p, p ≤ last 0 cs →
      sizeOfMask (fun x => A p x ∧ ¬ Z p x) xs + sizeOfMask (fun x => Z p x ∧ ¬ A p x) xs ≤
        s p) :
    gapCost 0 cs ≤ sumTo s (last 0 cs + 1) := by
  apply chain_ge_closed s cs ch
  intro p pl
  refine ⟨sizeOfMask (Z p) xs,flat p pl,?_⟩
  have := card_dist_symm (A p) (Z p) xs
  have := card p pl
  have := close p pl
  omega

/-- CYCLIC_FLATS Theorem 2, lower bound. `A p` is the set of the `p`
lightest labels, `C p` the coloops of `M|A p`, `L p` the loops of
`M/A p` and `Z p` the cyclic flat of the lemma, whose size occurs in
the chain `0 :: cs`. Then `Σ_{p=0}^{m} (|C p| + |L p|) ≥ Σ_i ⌊g_i²/4⌋`. -/
theorem pivot_sum_ge (xs : List α) (cs : List Nat) (ch : Chain 0 cs)
    (A Z C L : Nat → Mask α)
    (card : ∀ p, p ≤ last 0 cs → sizeOfMask (A p) xs = p)
    (flat : ∀ p, p ≤ last 0 cs → sizeOfMask (Z p) xs = 0 ∨ sizeOfMask (Z p) xs ∈ cs)
    (cyc : ∀ p, p ≤ last 0 cs → ∀ x, A p x → ¬ C p x → Z p x)
    (cl : ∀ p, p ≤ last 0 cs → ∀ x, Z p x → ¬ A p x → L p x) :
    gapCost 0 cs ≤
      sumTo (fun p => sizeOfMask (C p) xs + sizeOfMask (L p) xs) (last 0 cs + 1) :=
  pivot_sum_ge_symm xs cs ch A Z _ card flat
    (fun p pl => symmDiff_le (A p) (Z p) (C p) (L p) xs (cyc p pl) (cl p pl))

/-! ### The converse -/

/-- Every cut `p` in a gap `[a, b)` of the chain settles at most
`b − a` labels. -/
def Within (s : Nat → Nat) : Nat → List Nat → Prop
  | _, [] => True
  | a, b :: t => (∀ p, a ≤ p → p < b → s p ≤ b - a) ∧ Within s b t

theorem block_sum_le_from (s : Nat → Nat) (a : Nat) (cs : List Nat) (ch : Chain a cs)
    (w : Within s a cs) : sumTo s (last a cs) ≤ sumTo s a + gapSq a cs := by
  induction cs generalizing a with
  | nil => simp only [gapSq,last]; omega
  | cons b t ih =>
    have tail := ih b ch.2 w.2
    obtain ⟨g,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt ch.1)
    subst e
    have head : sumTo (fun i => s (a + i)) g ≤ g * g := by
      apply sumTo_le_const
      intro i m
      have := w.1 (a + i) (by omega) (by omega)
      omega
    rw [sumTo_add] at tail
    simp only [gapSq,last,Nat.add_sub_cancel_left]
    omega

/-- CYCLIC_FLATS Theorem 2, converse arithmetic: if a cut inside a gap
of length `g` settles at most `g` labels then `Σ_{p<m} s p ≤ Σ_i g_i²`. -/
theorem block_sum_le (s : Nat → Nat) (cs : List Nat) (ch : Chain 0 cs)
    (w : Within s 0 cs) : sumTo s (last 0 cs) ≤ gapSq 0 cs := by
  have := block_sum_le_from s 0 cs ch w
  simp only [sumTo] at this
  omega

end LinearMatroid.CyclicGap
