import LinearMatroid.HallTiming

/-! When a nonpartner loses its marginal during an ancestor scan, the
responsible label is live over the current prefix but dead after the
column. These two inequalities propagate down a tree. -/
namespace LinearMatroid.HallForest
open InversionMatch DirectExchange ExchangeCover SwapComponents HallDelay HallTiming
variable {α ι : Type} {M : Rank α} {p : Order α}
    {R A : α → α → Prop} {S : Mask α}

/-- Move the downset of the column ahead of the other ideal.
The two orders have the same winners. A new trigger outside
the intersection would win in only the first order. -/
theorem lift {q r : Order α} {E D : Mask α} {c : α} (j : Nat)
    (live : raises M c E) (small : Sub D (scan E q j))
    (agree : ∀ i, win M q i → win M r i)
    (move : ∀ i, q.pos i < j → ¬ E i →
      Sub (add c (scan E q (q.pos i))) (fun v => r.pos v < r.pos i)) :
    raises M c D := by
  apply Rank.smaller small
  apply Classical.byContradiction
  intro dead
  obtain ⟨z,lt,w,l⟩ := blocker live j dead
  let J := scan E q (q.pos z)
  have ne : ¬ E z := by
    intro ez
    have mem : J z := Or.inl ez
    have eq : add z J = J := by funext v; unfold add; grind
    exact l (eq.symm ▸ (show raises M c J from w))
  have comm : add z (add c J) = add c (add z J) := by funext v; unfold add; grind
  change M.r J < M.r (add c J) at w
  change ¬ M.r (add z J) < M.r (add c (add z J)) at l
  have step := M.step z (add c J)
  rw [comm] at step
  have wz : M.r J < M.r (add z J) := by omega
  have late := agree z (Rank.smaller (fun _ h => Or.inr h) wz)
  have good : M.r (add c J) < M.r (add z (add c J)) :=
    Rank.smaller (move z lt ne) late
  rw [comm] at good
  have := M.step z J
  omega

structure Node (α : Type) where
  col : α
  seed : Mask α
  q : Order α
  stop : Nat

def contextAt (n : Node α) (i : α) := scan n.seed n.q (n.q.pos i)

structure Valid (M : Rank α) (R A : α → α → Prop) (S : Mask α)
    (p : Order α) (n : Node α) : Prop where
  order : respects R n.q
  anc : ∀ i, n.q.pos i < n.stop → S i → A i n.col ∧ i ≠ n.col
  before : ∀ i, n.q.pos i < n.stop → p.pos i < p.pos n.col → n.seed i
  winCol : win M p n.col
  legal : ideal R n.seed
  free : avail R n.seed n.col
  live : raises M n.col n.seed
  dead : ¬ raises M n.col (scan n.seed n.q n.stop)

def candidate (M : Rank α) (S : Mask α) (n : Node α) (i : α) :=
  win M n.q i ∧ n.q.pos i < n.stop ∧ ¬ S i

def fires (M : Rank α) (S : Mask α) (n : Node α) (i : α) :=
  candidate M S n i ∧ raises M i (contextAt n i) ∧
    ¬ raises M i (add n.col (contextAt n i))

theorem find {n : Node α} (v : Valid M R A S p n)
    (bad : ¬ partner M R A S p n.col) : ∃ i, fires M S n i := by
  apply Classical.byContradiction
  intro none
  apply bad
  apply targetTrigger v.order n.stop v.anc _ v.before v.winCol v.legal v.free v.live v.dead
  intro i w h l d
  exact Classical.byContradiction fun neg => none ⟨i,⟨w,h,neg⟩,l,d⟩

/-- The child's seed, column and strict prefix at the connecting winner
are all contained in the parent's prefix there. -/
def link (n m : Node α) (i : α) :=
  Sub (add m.col (contextAt m i)) (contextAt n i)

theorem incompatible {n m : Node α} {i : α} (e : link n m i)
    (x : fires M S n i) (y : fires M S m i) : False :=
  y.2.2 (Rank.smaller e x.2.1)

/-- A branch with a single boundary supplies its connecting label. -/
theorem supply (nodes : ι → Node α) (height : ι → Nat)
    (incoming : ι → Mask α)
    (valid : ∀ k, Valid M R A S p (nodes k))
    (route : ∀ k i, candidate M S (nodes k) i → ¬ incoming k i →
      ∃ m, height m < height k ∧ link (nodes k) (nodes m) i ∧
        ∀ j, incoming m j → j = i)
    (bad : ∀ k, ¬ partner M R A S p (nodes k).col)
    (root : ι) : ∃ i, incoming root i ∧ fires M S (nodes root) i := by
  have up (h : Nat) (k : ι) (eq : height k = h) :
      ∃ i, incoming k i ∧ fires M S (nodes k) i := by
    induction h using Nat.strongRecOn generalizing k with
    | ind h ih =>
      obtain ⟨i,f⟩ := find (valid k) (bad k)
      by_cases yes : incoming k i
      · exact ⟨i,yes,f⟩
      obtain ⟨m,lt,e,only⟩ := route k i f.1 yes
      obtain ⟨j,a,b⟩ := ih (height m) (by omega) m rfl
      exact False.elim (incompatible e f (only j a ▸ b))
  exact up _ root rfl

/-- A root with no incoming label forces a partner somewhere in
the finite family. A nonroot need only route labels other than
its own incoming one. -/
theorem descent (nodes : ι → Node α) (height : ι → Nat)
    (incoming : ι → Mask α)
    (valid : ∀ k, Valid M R A S p (nodes k))
    (route : ∀ k i, candidate M S (nodes k) i → ¬ incoming k i →
      ∃ m, height m < height k ∧ link (nodes k) (nodes m) i ∧
        ∀ j, incoming m j → j = i)
    (root : ι) (empty : ∀ i, ¬ incoming root i) :
    ∃ k, partner M R A S p (nodes k).col := by
  apply Classical.byContradiction
  intro none
  obtain ⟨i,hi,_⟩ := supply nodes height incoming valid route
    (fun k e => none ⟨k,e⟩) root
  exact empty i hi

end LinearMatroid.HallForest
