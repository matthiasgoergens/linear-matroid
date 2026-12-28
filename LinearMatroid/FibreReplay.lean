import LinearMatroid.TreeReplay

/-! Fixed-basis rivals and cycle witnesses in FIBRE_REPLAY.md. -/
namespace LinearMatroid.FibreReplay
open TreeSlots TreeReplay
variable {V : Type} {T U : Layout V} {A B : Cut V} {k a : Nat}
  {p q : V → Nat} {F E : V → V → Prop}

/-- The same rival order must account for every request graph.
F holds in every realisation of the rival basis. -/
def Fits (T : Layout V) (A : Cut V) (k : Nat) (p : V → Nat)
    (F : V → V → Prop) (a : Nat) : Prop :=
  ∃ q : V → Nat, (∀ x y, F x y → q x < q y) ∧ Bound T A k p q a

theorem change (h : Fits U B k p F a) (z : List V)
    (incl : ∀ x, A x → x ∉ z → B x)
    (cuts : ∀ c, U.use c → ∀ x y, (A x ∧ x ∉ z) → (A y ∧ y ∉ z) →
      crosses c x y → ∃ d, T.use d ∧ ∀ u, (A u ∧ u ∉ z) → (d u ↔ c u)) :
    Fits T A k p F (a+z.length) := by
  obtain ⟨r,f,g⟩ := h
  exact ⟨r,f,TreeReplay.change g z incl cuts⟩

/-- A nonempty directed walk. Only the comparison arcs use vertices
in the charged support S. Forced arcs can pass through other labels. -/
inductive Walk (F E : V → V → Prop) (S : Cut V) : V → V → Prop
  | free {x y} : F x y → Walk F E S x y
  | ask {x y} : E x y → S x → S y → Walk F E S x y
  | join {x y z} : Walk F E S x y → Walk F E S y z → Walk F E S x z

theorem increasing {S : Cut V} {x y : V} (w : Walk F E S x y)
    (f : ∀ i j, F i j → q i < q j)
    (e : ∀ i j, E i j → S i → S j → q i < q j) : q x < q y := by
  induction w with
  | free h => exact f _ _ h
  | ask h i j => exact e _ _ h i j
  | join _ _ l r => exact Nat.lt_trans l r

theorem hit (z : List V) (f : ∀ i j, F i j → q i < q j)
    (e : ∀ i j, E i j → i ∉ z → j ∉ z → q i < q j)
    (S : Cut V) (cycle : ∃ x, Walk F E S x x) : ∃ i ∈ z, S i := by
  obtain ⟨x,w⟩ := cycle
  apply Classical.byContradiction
  intro no
  exact Nat.lt_irrefl _ (increasing w f fun i j h u v =>
    e i j h (fun l => no ⟨i,l,u⟩) (fun r => no ⟨j,r,v⟩))

theorem charge (z : List V) (ss : List (Cut V))
    (sep : ss.Pairwise (fun S R => ∀ x, S x → ¬R x))
    (hits : ∀ S ∈ ss, ∃ i ∈ z, S i) : ss.length ≤ z.length := by
  classical
  induction ss generalizing z with
  | nil => simp
  | cons s ss ih =>
    obtain ⟨x,hx,h⟩ := hits s (by simp)
    obtain ⟨l,r,rfl⟩ := List.append_of_mem hx
    obtain ⟨off,tail⟩ := List.pairwise_cons.mp sep
    have b := ih (l++r) tail (by
      intro S hs
      obtain ⟨y,hy,v⟩ := hits S (by simp [hs])
      have ne : y ≠ x := fun eq => off S hs x h (eq ▸ v)
      exact ⟨y,by simpa [ne] using hy,v⟩)
    simp only [List.length_cons,List.length_append] at *
    omega

theorem cycles (h : Fits T A k p F a) (w : width T E k)
    (ok : ∀ i j, E i j → A i ∧ A j ∧ p i < p j)
    (ss : List (Cut V)) (sep : ss.Pairwise (fun S R => ∀ x, S x → ¬R x))
    (closed : ∀ S ∈ ss, ∃ x, Walk F E S x x) : ss.length ≤ a := by
  obtain ⟨r,f,b⟩ := h
  obtain ⟨z,c,e⟩ := b E w ok
  exact Nat.le_trans (charge z ss sep (fun S m => hit z f e S (closed S m))) c

theorem twisted {a b c d : V} {S : Cut V}
    (ba : F b a) (dc : F d c) (ad : E a d) (cb : E c b)
    (sa : S a) (sb : S b) (sc : S c) (sd : S d) : Walk F E S a a :=
  .join (.ask ad sa sd) (.join (.free dc) (.join (.ask cb sc sb) (.free ba)))

/-- One bad event, measured by probability times the occurrence count.
The prediction and four-corner charges use opposite conventions for
error (misses versus symmetric difference). -/
theorem volume (n misses bad k children : Rat)
    (fail : 2048*bad ≤ n) (predict : misses ≤ n/2048+bad)
    (bits : k = 2*misses) (square : children ≤ n/8+32*k) :
    16*children ≤ 3*n := by grind

/-- Cauchy for four nonnegative child costs already summed in
expectation. S is the sum of their expected squares. -/
theorem contraction (n m S W Y : Rat)
    (keys : 0 ≤ m)
    (size : 16*Y ≤ 3*n) (second : S ≤ m*Y)
    (four : W*W ≤ 4*S) (root : 0 ≤ n*m) :
    64*(W*W) ≤ 49*(n*m) := by
  have := Rat.mul_nonneg keys (show 0 ≤ 3*n-16*Y by grind)
  grind

end LinearMatroid.FibreReplay
