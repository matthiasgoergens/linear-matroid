import LinearMatroid.AnchorBarrier

/-! Rank-sensitive interpolation of two opposite chains. A query asks
whether outsider x is earlier than threshold i. No outsider comparisons. -/
namespace LinearMatroid.SpanSlots
open RectangleSpan
variable {α : Type}

abbrev Cuts (α : Type) := Nat → Mask α
abbrev Law (α : Type) := Cuts α → Prop

inductive Can : Law α → (Law α → Prop) → Nat → Prop where
  | stop {p g n} : g p → Can p g n
  | ask {p g n} (i : Nat) (x : α) :
    Can (fun w => p w ∧ w i x) g n →
    Can (fun w => p w ∧ ¬ w i x) g n → Can p g (n+1)

theorem Can.weaken {p : Law α} {g n m} (a : Can p g n) (le : n ≤ m) : Can p g m := by
  induction a generalizing m with
  | stop h => exact .stop h
  | ask i x _ _ l r =>
    cases m with
    | zero => omega
    | succ => exact .ask i x (l (by omega)) (r (by omega))

theorem Can.bind {p : Law α} {g t n m} (a : Can p g n)
    (next : ∀ q, (∀ w, q w → p w) → g q → Can q t m) : Can p t (n+m) := by
  induction a with
  | stop h => exact (next _ (fun _ e => e) h).weaken (by omega)
  | ask i x _ _ l r =>
    rw [Nat.add_right_comm]
    exact .ask i x (l fun q s => next q (fun w h => (s w h).1))
      (r fun q s => next q (fun w h => (s w h).1))

def neg (A : Mask α) : Mask α := fun x => ¬ A x

/-- Spanning in every enlarged context. -/
def held (M : Rank α) (A T : Mask α) :=
  ∀ B, Sub T B → ∀ x, A x → M.r (add x B) ≤ M.r B

theorem insert (M : Rank α) (A T : Mask α) (x : α) (old : held M A T)
    (h : T x ∨ M.r (add x A) ≤ M.r A) (mono : Mono M)
    (finite : ∃ xs : List α, ∀ y, y ∈ xs) : held M (add x A) T := by
  intro B tb y hy
  rcases hy with rfl|ha
  · rcases h with hit|lose
    · rw [show add y B = B by funext z; simp [add]; grind [Sub]]
      exact Nat.le_refl _
    obtain ⟨xs,full⟩ := finite
    let ext (ts : List α) := fun z => B z ∨ (z ∈ ts ∧ A z)
    have eq (ts : List α) : M.r (ext ts) = M.r B := by
      induction ts with
      | nil => rw [show ext [] = B by funext z; simp [ext]]
      | cons z ts ih =>
        by_cases hz : A z
        · rw [show ext (z::ts) = add z (ext ts) by funext u; simp [ext,add]; grind]
          have := old (ext ts) (fun u e => .inl (tb u e)) z hz
          have := M.step z (ext ts)
          omega
        · rw [show ext (z::ts) = ext ts by funext u; simp [ext]; grind, ih]
    have := M.diminish y A (ext xs) (fun z e => .inr ⟨full z,e⟩)
    have ub : M.r (add y B) ≤ M.r (add y (ext xs)) :=
      mono (fun _ e => Or.imp_right Or.inl e)
    have := eq xs
    omega
  · exact old B tb y ha

def cap (M N : Rank α) (A B : Mask α) :=
  (M.r B - M.r A) + (N.r (neg A) - N.r (neg B))

def ok (M N : Rank α) (w : Cuts α) (i : Nat) (A : Mask α) :=
  held M A (w i) ∧ held N (neg A) (neg (w i))

theorem pivot (M N : Rank α) (mm : Mono M) (mn : Mono N)
    (finite : ∃ xs : List α, ∀ y, y ∈ xs)
    (i : Nat) (A B : Mask α) (p : Law α) (L R : Mask α)
    (lo : Sub A L) (hi : Sub (neg B) R) (apart : ∀ x, L x → ¬ R x)
    (sound : ∀ w, p w → held M L (w i) ∧ held N R (neg (w i))) :
    Can p (fun q => ∃ C, Sub A C ∧ Sub C B ∧ ∀ w, q w → ok M N w i C)
      (M.r B - M.r L + (N.r (neg A) - N.r R)) := by
  obtain ⟨xs,full⟩ := finite
  suffices aux : ∀ ts : List α, ∀ p : Law α, ∀ L R : Mask α,
      Sub A L → Sub (neg B) R → (∀ x, L x → ¬ R x) →
      (∀ x, L x ∨ R x ∨ x ∈ ts) →
      (∀ w, p w → held M L (w i) ∧ held N R (neg (w i))) →
      Can p (fun q => ∃ C, Sub A C ∧ Sub C B ∧ ∀ w, q w → ok M N w i C)
        (M.r B - M.r L + (N.r (neg A) - N.r R)) from
    aux xs p L R lo hi apart (fun x => .inr (.inr (full x))) sound
  intro ts
  induction ts with
  | nil =>
    intro p L R lo hi apart cover sound
    have e : neg L = R := by funext x; have := cover x; simp [neg] at *; grind
    exact .stop ⟨L,lo,fun x h => Classical.byContradiction (fun b => apart x h (hi x b)),
      fun w hw => by unfold ok; rw [e]; exact sound w hw⟩
  | cons x ts ih =>
    intro p L R lo hi apart cover sound
    by_cases used : L x ∨ R x
    · exact ih p L R lo hi apart (fun z => by have := cover z; simp at this; grind) sound
    have left (q : Law α) (sub : ∀ w, q w → p w)
        (h : ∀ w, q w → w i x ∨ M.r (add x L) ≤ M.r L) :=
      ih q (add x L) R (fun z hz => .inr (lo z hz)) hi
        (by simp [add]; grind) (fun z => by have := cover z; simp [add] at *; grind)
        (fun w hw => ⟨insert M L _ x (sound w (sub w hw)).1 (h w hw) mm ⟨xs,full⟩,
          (sound w (sub w hw)).2⟩)
    have right (q : Law α) (sub : ∀ w, q w → p w)
        (h : ∀ w, q w → ¬ w i x ∨ N.r (add x R) ≤ N.r R) :=
      ih q L (add x R) lo (fun z hz => .inr (hi z hz))
        (by simp [add]; grind) (fun z => by have := cover z; simp [add] at *; grind)
        (fun w hw => ⟨(sound w (sub w hw)).1,
          insert N R _ x (sound w (sub w hw)).2 (h w hw) mn ⟨xs,full⟩⟩)
    have ml := M.step x L
    have nr := N.step x R
    by_cases u : M.r (add x L) ≤ M.r L
    · exact (left p (fun _ e => e) (fun _ _ => .inr u)).weaken (by omega)
    by_cases v : N.r (add x R) ≤ N.r R
    · exact (right p (fun _ e => e) (fun _ _ => .inr v)).weaken (by omega)
    have up : M.r (add x L) ≤ M.r B := mm (by
      intro z hz; simp [add] at hz; unfold Sub neg at hi; grind)
    have down : N.r (add x R) ≤ N.r (neg A) := mn (by
      intro z hz; simp [add] at hz; unfold Sub at lo; unfold neg; grind)
    refine (Can.ask (p := p) (n := M.r B - M.r L + (N.r (neg A) - N.r R) - 1) i x
      ?_ ?_).weaken (by omega)
    · exact (left _ (fun _ h => h.1) (fun _ h => .inl h.2)).weaken (by omega)
    · exact (right _ (fun _ h => h.1) (fun _ h => .inl h.2)).weaken (by omega)

def Sol (M N : Rank α) (l r : Nat) (A B : Mask α) (p : Law α) :=
  ∃ f : Cuts α, f l = A ∧ f r = B ∧
    (∀ i j, l ≤ i → i ≤ j → j ≤ r → Sub (f i) (f j)) ∧
    ∀ w, p w → ∀ i, l ≤ i → i ≤ r → ok M N w i (f i)

theorem join {M N : Rank α} {l i r : Nat} {A B C : Mask α} {p q : Law α}
    (li : l < i) (ir : i < r) (sub : ∀ w, q w → p w)
    (left : Sol M N l i A C p) (right : Sol M N i r C B q) : Sol M N l r A B q := by
  obtain ⟨f,fl,fi,fm,fo⟩ := left
  obtain ⟨g,gi,gr,gm,go⟩ := right
  refine ⟨fun j => if j ≤ i then f j else g j, by simp [(Nat.le_of_lt li),fl],
    by simp [Nat.not_le.mpr ir,gr], ?_, ?_⟩
  · intro a b la ab br
    dsimp only
    split <;> split
    · exact fm a b la ab (by omega)
    · have u := fm a i la (by omega) (by omega)
      have v := gm i b (by omega) (by omega) br
      rw [fi] at u
      rw [gi] at v
      exact fun z hz => v z (u z hz)
    · omega
    · exact gm a b (by omega) ab br
  · intro w hw j lj jr
    dsimp only
    split
    · exact fo w (sub w hw) j lj (by omega)
    · exact go w hw j (by omega) jr

theorem slots (M N : Rank α) (mm : Mono M) (mn : Mono N)
    (finite : ∃ xs : List α, ∀ y, y ∈ xs)
    (h l r : Nat) (lt : l < r) (len : r-l ≤ 2^h)
    (A B : Mask α) (ab : Sub A B) (p : Law α)
    (sorted : ∀ w, p w → ∀ i j, i ≤ j → Sub (w i) (w j))
    (oa : ∀ w, p w → ok M N w l A) (ob : ∀ w, p w → ok M N w r B) :
    Can p (Sol M N l r A B) (h * cap M N A B) := by
  induction h generalizing l r A B p with
  | zero =>
    simp at len
    refine .stop ⟨fun j => if j ≤ l then A else B, by simp,
      by simp [Nat.not_le.mpr lt], ?_, ?_⟩
    · intro i j li ij jr
      dsimp only
      split <;> split
      · exact fun _ e => e
      · exact ab
      · omega
      · exact fun _ e => e
    · intro w hw j lj jr
      dsimp only
      split
      · rw [show j = l by omega]; exact oa w hw
      · rw [show j = r by omega]; exact ob w hw
  | succ h ih =>
    rw [Nat.pow_succ] at len
    by_cases small : r-l ≤ 2^h
    · exact (ih l r lt small A B ab p sorted oa ob).weaken (by rw [Nat.succ_mul]; omega)
    let i := (l+r)/2
    have li : l < i := by unfold i; omega
    have ir : i < r := by unfold i; omega
    have cut := pivot M N mm mn finite i A B p A (neg B)
      (fun _ e => e) (fun _ e => e) (fun x hx hn => hn (ab x hx))
      (fun w hw => ⟨fun D hd => (oa w hw).1 D (fun x e => hd x (sorted w hw l i (Nat.le_of_lt li) x e)),
        fun D hd => (ob w hw).2 D (fun x e => hd x (fun u => e (sorted w hw i r (Nat.le_of_lt ir) x u)))⟩)
    rw [Nat.succ_mul, Nat.add_comm]
    apply cut.bind
    intro q sub hit
    obtain ⟨C,ac,cb,oc⟩ := hit
    have eq : cap M N A B = cap M N A C + cap M N C B := by
      have := mm ac
      have := mm cb
      have := mn (show Sub (neg C) (neg A) from fun x e u => e (ac x u))
      have := mn (show Sub (neg B) (neg C) from fun x e u => e (cb x u))
      unfold cap
      omega
    rw [eq, Nat.mul_add]
    apply (ih l i li (by unfold i; omega) A C ac q (fun w e => sorted w (sub w e))
      (fun w e => oa w (sub w e)) oc).bind
    intro t ts left
    rw [← Nat.add_zero (h * _)]
    apply (ih i r ir (by unfold i; omega) C B cb t (fun w e => sorted w (sub w (ts w e)))
      (fun w e => oc w (ts w e)) (fun w e => ob w (sub w (ts w e)))).bind
    exact fun _ s right => .stop (join li ir s left right)


theorem interpolate (M N : Rank α) (mm : Mono M) (mn : Mono N)
    (finite : ∃ xs : List α, ∀ y, y ∈ xs)
    (h m : Nat) (len : m+1 ≤ 2^h) (p : Law α)
    (sorted : ∀ w, p w → ∀ i j, i ≤ j → Sub (w i) (w j))
    (first : ∀ w, p w → w 0 = fun _ => False)
    (last : ∀ w, p w → w (m+1) = fun _ => True) :
    Can p (Sol M N 0 (m+1) (fun _ => False) (fun _ => True))
      (h * (M.r (fun _ => True) + N.r (fun _ => True))) := by
  have self (K : Rank α) (S : Mask α) : held K S S := by
    intro B sb x e
    rw [show add x B = B by funext z; simp [add]; grind [Sub]]
    exact Nat.le_refl _
  have result := slots M N mm mn finite h 0 (m+1) (by omega) len
    (fun _ => False) (fun _ => True) (fun _ _ => trivial) p sorted
    (by intro w hw; unfold ok; rw [first w hw]; exact ⟨self _ _,self _ _⟩)
    (by intro w hw; unfold ok; rw [last w hw]; exact ⟨self _ _,self _ _⟩)
  simpa [cap,M.zero,N.zero,show neg (α := α) (fun _ => False) = (fun _ => True) by funext x; simp [neg],show neg (α := α) (fun _ => True) = (fun _ => False) by funext x; simp [neg]] using result

/-- A fictional loss remains a loss with the real prefix and any common context. -/
theorem transfer (M : Rank α) (mm : Mono M)
    (finite : ∃ xs : List α, ∀ y, y ∈ xs) (C T D : Mask α)
    (safe : held M C T) (y : α)
    (loss : M.r (add y (fun z => C z ∨ D z)) ≤ M.r (fun z => C z ∨ D z)) :
    M.r (add y (fun z => T z ∨ D z)) ≤ M.r (fun z => T z ∨ D z) := by
  let S := fun z => T z ∨ D z
  have base : held M (fun z => C z ∨ D z) S := by
    intro B sb x hx
    rcases hx with e|e
    · exact safe B (fun z h => sb z (.inl h)) x e
    have bx := sb x (.inr e)
    rw [show add x B = B by funext z; simp [add]; grind]
    exact Nat.le_refl _
  exact insert M _ S y base (.inr loss) mm finite S (fun _ e => e) y (.inl rfl)

end LinearMatroid.SpanSlots
