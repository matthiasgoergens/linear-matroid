import LinearMatroid.ImprovingCuts

/-! Deterministic vote margins in a partially released two-copy basis. -/
namespace LinearMatroid.HalfVotes
open Classical Freeze LocalOrder

variable {α : Type}

/-- Every tight cut containing the recipient contains the donor. -/
def edge (tight : Mask (Mask α)) (price : α → Nat) (i j : α) :=
  price j < price i ∧ ∀ U, tight U → U j → U i

theorem along {T : Mask (Mask α)} {w : α → Nat} {i j k : α}
    (a : edge T w i j) (b : edge T w j k) : edge T w i k :=
  ⟨Nat.lt_trans b.1 a.1,fun U t h => a.2 U t (b.2 U t h)⟩

def plus (e : α → α → Prop) (S : Mask α) (x : α) := ∃ y, S y ∧ e y x
def minus (e : α → α → Prop) (S : Mask α) (x : α) := ∃ y, S y ∧ e x y

theorem exclusive (e : α → α → Prop) (S : Mask α)
    (trans : ∀ {x y z}, e x y → e y z → e x z)
    (stable : ∀ x y, S x → S y → ¬e x y) (x : α) :
    plus e S x → ¬ minus e S x := by
  rintro ⟨u,su,a⟩ ⟨v,sv,b⟩
  exact stable _ _ su sv (trans a b)

/-- The forward closure of a subset of sampled donors. -/
theorem forward (e : α → α → Prop) (S D : Mask α)
    (trans : ∀ {x y z}, e x y → e y z → e x z)
    (sub : Sub D S) (x y : α) (h : D x ∨ plus e S x) (a : e x y) :
    D y ∨ plus e S y := by
  right
  rcases h with hx | ⟨z,hz,b⟩
  · exact ⟨x,sub x hx,a⟩
  · exact ⟨z,hz,trans b a⟩

/-- Any closed set of labels gains weakly in count. Apply on the
occurrence matroid with A pulled back from labels. -/
theorem gain (M : Rank α) (B A : Mask α) (support : α → Mask α)
    (ins : ∀ y b, support y b → B b)
    (span : ∀ y, M.r (add y (support y)) ≤ M.r (support y))
    (xs : List α) (full : ∀ x, x ∈ xs)
    (closedAt : ∀ x t, (x::t) <:+ xs → ∀ y ∈ t, ¬A y → ∀ b, support y b → A b → b ∈ t)
    (basis : M.r (fun b => B b ∧ ¬A b) + sizeOfMask (fun x => B x ∧ A x) xs = M.r B)
    (maximal : ∀ C, Sub B C → M.r C = M.r B) :
    sizeOfMask (fun x => B x ∧ A x) xs ≤
      tally (fun x t => A x ∧ takeItem M allItems x t) xs := by
  let C := fun b => B b ∧ ¬A b
  have lift (ys : List α) (s : ys <:+ xs) :
      tally (pick M C A) ys ≤ tally (fun x t => A x ∧ takeItem M allItems x t) ys := by
    induction ys with
    | nil => simp [tally]
    | cons x t ih =>
      specialize ih ((List.suffix_cons x t).trans s)
      have good : pick M C A x t → A x ∧ takeItem M allItems x t := fun h =>
        ⟨h.1,ImprovingCuts.lift M B A support ins span x t (closedAt x t s) h⟩
      simp only [tally]
      grind
  have eq := total M C A xs
  rw [maximal (pool C A xs) (by
                    intro x hx
                    by_cases a : A x
                    · exact Or.inr ⟨full x,a⟩
                    · exact Or.inl ⟨hx,a⟩)] at eq
  change M.r C + _ = _ at basis
  have := lift xs (List.suffix_refl _)
  omega

theorem margin (sampleFull sampleEmpty sampleSplit p m badFull badEmpty badP badM
    splitLose splitWin : Nat)
    (split : splitLose + splitWin = sampleSplit)
    (left : 2*badFull + splitLose + badP ≤ p - badP)
    (right : 2*badEmpty + splitWin + badM ≤ m - badM)
    (hp : badP ≤ p) (hm : badM ≤ m) :
    2*(badFull+badEmpty+badP+badM) + (sampleFull+sampleEmpty+sampleSplit) ≤
      sampleFull+sampleEmpty+p+m := by omega

/-- Put every neutral on the same side. The outgoing set is the
sampled sources D and the held labels marked positive. -/
theorem partitionClosed (e : α → α → Prop) (S D : Mask α)
    (trans : ∀ {x y z}, e x y → e y z → e x z)
    (stable : ∀ x y, S x → S y → ¬e x y)
    (sub : Sub D S) (defaultPlus : Prop) (x y : α)
    (hx : D x ∨ (¬S x ∧ (plus e S x ∨ (defaultPlus ∧ ¬minus e S x))))
    (xy : e x y) :
    D y ∨ (¬S y ∧ (plus e S y ∨ (defaultPlus ∧ ¬minus e S y))) := by
  right
  rcases hx with d | ⟨_,p | ⟨a,b⟩⟩
  · exact ⟨fun sy => stable _ _ (sub _ d) sy xy,Or.inl ⟨x,sub _ d,xy⟩⟩
  · obtain ⟨z,sz,zx⟩ := p
    exact ⟨fun sy => stable _ _ sz sy (trans zx xy),Or.inl ⟨z,sz,trans zx xy⟩⟩
  · exact ⟨fun sy => b ⟨y,sy,xy⟩,Or.inr ⟨a,fun ⟨z,sz,yz⟩ => b ⟨z,sz,trans xy yz⟩⟩⟩

/-- Any price prefix of a forward closed set remains closed. -/
theorem truncate (T : Mask (Mask α)) (w : α → Nat) (A : Mask α)
    (closed : ∀ x y, A x → edge T w x y → A y)
    (t : Nat) (x y : α) (h : A x ∧ w x ≤ t) (e : edge T w x y) :
    A y ∧ w y ≤ t :=
  ⟨closed x y h.1 e, Nat.le_trans (Nat.le_of_lt e.1) h.2⟩

end LinearMatroid.HalfVotes
