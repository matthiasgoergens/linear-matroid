import LinearMatroid.RankTail
import LinearMatroid.SwapQueries

/-! Move an ideal of competitors first. Two rank increments control
the surviving targets and lost donors in the proxy suffix. -/
namespace LinearMatroid.BlockCompetitors
open Classical LocalOrder Freeze RankTail SwapComponents
noncomputable section
variable {α : Type}

/-- Prefix an ideal, retaining proxy order on the complement. -/
def front (I : Mask α) (a b : α → Nat) (n : Nat) (x : α) :=
  if I x then a x else n + b x

theorem lawful {p : α → α → Prop} {I : Mask α} {a b : α → Nat} {n : Nat}
    (closedI : ideal p I) (ha : valid p a) (hb : valid p b) (small : ∀ x, a x < n) :
    valid p (front I a b n) := by
  constructor
  · intro x y e
    have := small x
    have := small y
    unfold front at e
    split at e <;> split at e
    · exact ha.1 x y e
    · omega
    · omega
    · exact hb.1 x y (by omega)
  · intro x y r
    have := small x
    have := ha.2 x y r
    have := hb.2 x y r
    have := closedI x y r
    unfold front
    split <;> split <;> grind

theorem suffix {I : Mask α} {a b : α → Nat} {n : Nat}
    (M : Rank α) (small : ∀ z, a z < n) (x : α) (out : ¬I x)
    (t : List α) (tail : ∀ z, z ∈ t ↔ b z < b x) :
    win M (front I a b n) x ↔ pick M I allItems x t := by
  have eq : (fun z => front I a b n z < front I a b n x) = pool I allItems t := by
    funext z
    have := small z
    simp only [front,out,pool,seen,allItems,tail]
    split <;> grind
  simp only [win,eq,pick,allItems,true_and]

theorem restrictCount (M : Rank α) (I A : Mask α) (xs : List α) :
    hits A (pick M I allItems) xs ≤ tally (pick M I A) xs := by
  unfold hits
  induction xs with
  | nil => simp [tally]
  | cons x t ih =>
    have imp : A x ∧ pick M I allItems x t → pick M I A x t := by
      rintro ⟨a,_,h⟩
      exact ⟨a, Rank.smaller (fun _ e => Or.imp id (fun z => ⟨z.1,trivial⟩) e) h⟩
    simp only [tally]
    grind

theorem targets (M : Rank α) (I T : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) :
    M.r I + hits T (pick M I allItems) xs ≤ M.r (join I T) := by
  have h := total M I T xs
  rw [show pool I T xs = join I T by funext x; simp [pool,join,seen,full]] at h
  have := restrictCount M I T xs
  omega

/-- Cover all surviving occurrences outside Y with K. In particular
K can be the proxy basis minus Y, by diminishing returns. -/
theorem donors (M : Rank α) (I K Y : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs)
    (cover : ∀ x t, (∃ pre, xs = pre ++ x::t) →
      takeItem M allItems x t → K x ∨ Y x) :
    M.r allItems ≤ M.r (join I K) + hits Y (pick M I allItems) xs := by
  have split : ∀ ys : List α, (∃ pre, xs = pre ++ ys) →
      tally (pick M I allItems) ys ≤
      hits K (pick M I allItems) ys + hits Y (pick M I allItems) ys := by
    intro ys
    induction ys with
    | nil => simp [hits,tally]
    | cons x t ih =>
      rintro ⟨pre,e⟩
      specialize ih ⟨pre ++ [x],by simp [e]⟩
      have imp (h : pick M I allItems x t) : K x ∨ Y x :=
        cover x t ⟨pre,e⟩ ⟨trivial,Rank.smaller (fun _ z => Or.inr z) h.2⟩
      simp only [hits,tally] at *
      grind
  have a := split xs ⟨[],rfl⟩
  have b := targets M I K xs full
  have c := total M I allItems xs
  rw [show pool I allItems xs = allItems by funext x; simp [pool,seen,full,allItems]] at c
  omega

/-- The union of the chosen blocker ideals can contain a target.
A cheap spanning certificate inside the union still forces its loss. -/
theorem blocked {I S : Mask α} {a b : α → Nat} {n : Nat}
    (M : Rank α) (small : ∀ z, a z < n) (x : α)
    (prior : ∀ z, S z → I z ∧ a z < a x)
    (span : M.r (add x S) ≤ M.r S) :
    ¬win M (front I a b n) x := by
  intro hx
  apply Nat.not_lt_of_ge span
  apply Rank.smaller (B := fun z => front I a b n z < front I a b n x) _ hx
  intro z m
  obtain ⟨inside,lt⟩ := prior z m
  have := small z
  simp only [front,inside,ite_true]
  split <;> omega

/-- Cutoff error on a failed transfer, with the donor's block
specified only after the cutoffs have been chosen. -/
theorem mistake {ι : Type} (u : α → Nat) (B : ι → Mask α)
    (cut : ι → Nat) (W : Mask α) (x : α) (y : ι → α)
    (lost : ¬W x) (donors : ∀ i, B i x → B i (y i) ∧ W (y i) ∧ u x < u (y i)) :
    let accept := fun z => ∀ i, B i z → u z ≤ cut i
    (accept x ∧ ¬W x) ∨ ∃ i, B i x ∧ W (y i) ∧ ¬accept (y i) := by
  dsimp only
  apply Classical.byContradiction
  intro no
  apply no
  left
  refine ⟨?_,lost⟩
  intro i bx
  obtain ⟨by',wy,lt⟩ := donors i bx
  have ok : ∀ j, B j (y i) → u (y i) ≤ cut j :=
    Classical.byContradiction fun bad => no (.inr ⟨i,bx,wy,bad⟩)
  exact Nat.le_trans (Nat.le_of_lt lt) (ok i by')

/-- Each path witness lies outside its donor hyperplane. All
subsequent witnesses and the unpaid basis lie inside that hyperplane.
The path length in edges therefore lower-bounds the projection rank. -/
theorem triangular (M : Rank α) (I K : Mask α) (xs : List α)
    (full : ∀ z, z ∈ xs) (vs : List α)
    (inside : ∀ v ∈ vs, I v)
    (separate : ∀ v t, (∃ pre, vs = pre ++ v::t) →
      ∃ H : Mask α, Sub K H ∧ (∀ z ∈ t, H z) ∧ M.r H < M.r (add v H)) :
    M.r K + vs.length ≤ M.r (join I K) := by
  have all : tally (pick M K allItems) vs = vs.length := by
    clear inside
    induction vs with
    | nil => rfl
    | cons v t ih =>
      obtain ⟨H,k,l,a⟩ := separate v t ⟨[],rfl⟩
      have live : pick M K allItems v t :=
        ⟨trivial,Rank.smaller (fun z h => h.elim (k z) (fun m => l z m.1)) a⟩
      have rest := ih (fun y u h => by
        obtain ⟨pre,e⟩ := h
        exact separate y u ⟨v::pre,by simp [e]⟩)
      rw [tally,if_pos live,rest,List.length_cons,Nat.add_comm]
  have sub : Sub (pool K allItems vs) (join I K) :=
    fun z h => h.elim Or.inr (fun m => Or.inl (inside z m.1))
  have larger := total M (pool K allItems vs) (join I K) xs
  have eq : pool (pool K allItems vs) (join I K) xs = join I K := by
    funext z
    exact propext ⟨fun h => h.elim (sub z) (fun m => m.2), fun h => .inr ⟨full z,h⟩⟩
  rw [eq] at larger
  have count := total M K allItems vs
  omega

end
end LinearMatroid.BlockCompetitors
