import LinearMatroid.RareProbe

/-! Sparse sorted-row probes. All masses use a shared integer scale.
A trace follows one arbitrary forecast through the same global updates. -/
namespace LinearMatroid.SparseCover
open RareProbe

/-- Successful queries consume disjoint blocks of sufficient mass. -/
inductive Scan (K w : Nat) : Nat → Nat → Prop
  | done : Scan K w 0 0
  | yes {f p x} (block : w ≤ K*x) (tail : Scan K w f p) :
      Scan K w (f+1) (p+x)

theorem paid {K w f p} (s : Scan K w f p) : f*w ≤ K*p := by
  induction s with
  | done => simp
  | yes h _ ih => rw [Nat.succ_mul,Nat.mul_add]; omega

/-- A record is untouched, discounted for a proved hit, or boosted
for an unresolved forecast. -/
inductive Change (B x : Nat) : Nat → Nat → Nat → Prop
  | same : Change B x x 0 0
  | hit {y} (half : x = 2*y) : Change B x y 1 0
  | gap : Change B x (B*x) 0 1

inductive Run (K B : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | done {w x} (pos : w ≠ 0) (sub : x ≤ w) : Run K B w x 0 0 0 0 w x
  | row {w x z y f p g m t c d i j last r}
      (pos : w ≠ 0) (scan : Scan K w f p) (small : K*g ≤ w)
      (total : 2*z+p ≤ 2*w+2*B*g) (recChange : Change B x y i j)
      (rest : Run K B z y m t c d last r) :
      Run K B w x (m+1) (f+t) (i+c) (j+d) last r

theorem trace {K B w x m t c d last r} (s : Run K B w x m t c d last r) :
    RareProbe.Trace (2*K) (2*B) w m t last ∧ B^d*x = 2^c*r ∧ r ≤ last := by
  induction s with
  | done h sub => exact ⟨.nil h,by simp,sub⟩
  | @row w x z y f p g m t c d i j last r pos scan small total ch rest ih =>
    obtain ⟨tr,eq,sub⟩ := ih
    have nz : z ≠ 0 := by cases rest <;> assumption
    have h := Nat.mul_le_mul_left K total
    have u := Nat.mul_le_mul_left (2*B) small
    have v := paid scan
    have step : 2*K*z + f*w ≤ 2*K*w + 2*B*w := by grind
    refine ⟨.cons pos nz step tr,?_,sub⟩
    rw [Nat.pow_add,Nat.pow_add]
    cases ch with
    | same => simpa using eq
    | hit e => rw [e]; simp only [Nat.pow_zero,Nat.pow_one]; grind
    | gap => simp only [Nat.pow_zero,Nat.pow_one]; grind

/-- The initial scale cancels. Only proved hits cost a bit each. -/
theorem budget {K a w m t c d last r h scale : Nat}
    (s : Run K (2^a) w (2^scale) m t c d last r)
    (menu : w ≤ 2^(h+scale)) :
    2*K*(a*d) + t ≤ 2*K*(h+1+c) + 4*2^a*m := by
  obtain ⟨tr,e,sub⟩ := trace s
  have pos : w ≠ 0 := by cases s <;> assumption
  have large : a*d+scale ≤ c+last.log2 := by
    rw [← Nat.pow_mul,← Nat.pow_add] at e
    have l : 2^(a*d+scale) < 2^(c+(last.log2+1)) := by
      rw [e,Nat.pow_add 2 c]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt sub Nat.lt_log2_self)
        (Nat.pow_pos (by decide))
    apply Nat.le_of_not_gt
    intro bad
    exact Nat.not_le_of_gt l (Nat.pow_le_pow_right (by decide) (by omega))
  have lo := Nat.mul_le_mul_left (2*K) large
  have hi := tangent (2*K) w (h+scale) pos
  have div : 2*K*w/2^(h+scale) ≤ 2*K := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (2^(h+scale))]
    exact Nat.mul_le_mul_left _ menu
  have amort := amortised tr
  unfold potential at amort
  unfold line at amort hi
  unfold potential line at hi
  grind

/-- Choose K by rounding up B*m/h. -/
theorem errors {K a w m t c d last r h scale : Nat}
    (s : Run K (2^a) w (2^scale) m t c d last r)
    (menu : w ≤ 2^(h+scale)) (pos : 0 < K) (enough : 2^a*m ≤ K*h) :
    a*d ≤ 3*h+1+c := by
  have b := budget s menu
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*K by omega)
  grind

/-- The all-blank record pays for the global probes. -/
theorem comparisons {K a w m t last r h scale : Nat}
    (s : Run K (2^a) w (2^scale) m t 0 0 last r)
    (menu : w ≤ 2^(h+scale)) (pos : 0 < h)
    (roundUp : K*h ≤ 2^a*m+h) :
    t ≤ 8*2^a*m + 4*h := by
  have b := budget s menu
  have u := Nat.mul_le_mul_left K pos
  grind

/-- Preserve the benchmark inside the sorted cover. Each newly
forced vertex outside it must have an unresolved forecast. -/
theorem extend {α : Type} (edge possible : α → α → Prop) (S D report gap : α → Prop)
    (rough : ∀ x y, possible x y → S x ∨ S y)
    (internal : ∀ x y, S x → S y → possible x y → edge x y)
    (cover : ∀ x y, edge x y → D x ∨ D y)
    (sound : ∀ x, ¬ S x → (∃ y, S y ∧ ¬ D y ∧ (possible x y ∨ possible y x)) → report x)
    (precise : ∀ x, ¬ S x → report x → gap x ∨
      ∃ y, S y ∧ ¬ D y ∧ (edge x y ∨ edge y x)) :
    let T := fun x => D x ∨ (¬ S x ∧ report x)
    (∀ x, S x → (T x ↔ D x)) ∧ (∀ x, T x → ¬ D x → gap x) ∧
    ∀ x y, possible x y → T x ∨ T y := by
  dsimp
  refine ⟨by grind,?_,?_⟩
  · rintro x (h | ⟨hx,p⟩) nd
    · contradiction
    rcases precise x hx p with g | ⟨y,_,ny,e⟩
    · exact g
    cases e <;> grind
  · intro x y e
    by_cases dx : D x
    · exact .inl (.inl dx)
    by_cases dy : D y
    · exact .inr (.inl dy)
    rcases rough x y e with hx | hy
    · have ny : ¬ S y := fun hy => (cover x y (internal x y hx hy e)).elim dx dy
      exact .inr (.inr ⟨ny,sound y ny ⟨x,hx,dx,.inr e⟩⟩)
    · have nx : ¬ S x := fun hx => (cover x y (internal x y hx hy e)).elim dx dy
      exact .inl (.inr ⟨nx,sound x nx ⟨y,hy,dy,.inl e⟩⟩)

end LinearMatroid.SparseCover
