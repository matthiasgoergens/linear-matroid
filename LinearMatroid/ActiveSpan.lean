import LinearMatroid.StarEntropy

/-! Rank accounting for learning the span of true cells of a comparison matrix.
The contracted base is absorbed into the rank function, which need not
be normalized. Rows are sets, and reports are subsets of their rows. -/
namespace LinearMatroid.ActiveSpan
variable {α : Type}
abbrev S (α : Type) := α → Prop
def join (a b : S α) : S α := fun x => a x ∨ b x
def inc (a b : S α) := ∀ x, a x → b x

structure Cost (α : Type) where
  r : S α → Nat
  mono : ∀ {a b}, inc a b → r a ≤ r b
  dim : ∀ a b c, inc a b → r (join b c) + r a ≤ r (join a c) + r b

variable (f : Cost α)
def gain (a b : S α) := f.r (join a b) - f.r a

theorem total (a b : S α) : gain f a b + f.r a = f.r (join a b) :=
  Nat.sub_add_cancel (f.mono fun _ h => Or.inl h)

theorem smaller (a b c : S α) (h : inc a b) : gain f b c ≤ gain f a c := by
  have := f.dim a b c h
  unfold gain
  omega

/-- Replacing a full row by a report cannot increase its redundancy
with earlier rows. First enlarge the conditioning set, then the row. -/
theorem process (a b c x y : S α) (ab : inc a b) (bc : inc b c)
    (yx : inc y x) : gain f a y + gain f c x ≤ gain f a x + gain f b y := by
  have u := smaller f b c y bc
  have v := f.dim (join a y) (join a x) c (by unfold inc join at *; grind)
  have ac : inc a c := fun i h => bc i (ab i h)
  have eq (z : S α) : join (join a z) c = join c z := by
    funext i; apply propext; unfold join; specialize ac i; grind
  rw [eq, eq] at v
  have := total f a x
  have := total f a y
  have := total f c x
  have := total f c y
  omega

abbrev Pair (α : Type) := S α × S α
def collect (a : S α) (l : List (Pair α)) (p : Pair α → S α) : S α :=
  l.foldl (fun b i => join b (p i)) a

def marginal (a : S α) (l : List (Pair α)) (p : Pair α → S α) :=
  (l.map fun i => gain f a (p i)).sum

/-- The data processing inequality summed over T minus A.
x and y are accumulators for the full rows and reports respectively. -/
theorem reports (a x y : S α) (ay : inc a y) (yx : inc y x)
    (l : List (Pair α)) (ok : ∀ i ∈ l, inc i.2 i.1) :
    marginal f a l Prod.snd + f.r (collect x l Prod.fst) + f.r y ≤
    marginal f a l Prod.fst + f.r (collect y l Prod.snd) + f.r x := by
  induction l generalizing x y with
  | nil => simp [collect,marginal]; omega
  | cons i l ih =>
    have h := ok i (by simp)
    have step := process f a y x i.1 i.2 ay yx h
    have tail := ih (join x i.1) (join y i.2) (fun z hz => Or.inl (ay z hz))
      (by unfold inc join at *; grind) (by simp_all)
    have := total f x i.1
    have := total f y i.2
    simp only [collect,List.foldl_cons,marginal,List.map_cons,List.sum_cons] at *
    omega

/-- Chain bound for the right-hand overlap score. Each conditioning
set contains the intersection and the rows already revealed. -/
theorem chain (a : S α) (l : List (Pair α))
    (ok : ∀ i ∈ l, inc a i.2 ∧ ∀ j ∈ l, j ≠ i → inc j.1 i.2)
    (nd : l.Nodup) :
    (l.map fun i => gain f i.2 i.1).sum + f.r a ≤ f.r (collect a l Prod.fst) := by
  induction l generalizing a with
  | nil => simp [collect]
  | cons i l ih =>
    obtain ⟨hi,nd⟩ := List.nodup_cons.mp nd
    have tail := ih (join a i.1) (by
      intro j hj
      obtain ⟨u,v⟩ := ok j (by simp [hj])
      have w := v i (by simp) (by rintro rfl; contradiction)
      exact ⟨fun z hz => Or.elim hz (u z) (w z), fun k hk => v k (by simp [hk])⟩) nd
    have := smaller f a i.2 i.1 (ok i (by simp)).1
    have := total f a i.1
    simp only [collect,List.foldl_cons,List.map_cons,List.sum_cons] at *
    omega

/-- A sampled account splits over the pilot and residual, even if
the residual uses a strict subset of the unprocessed sample. -/
theorem account (sample pilot base rest : S α)
    (ps : inc pilot sample) (pb : inc pilot base) (rs : inc rest sample) :
    f.r pilot + gain f base rest ≤ f.r sample := by
  have := smaller f pilot base rest pb
  have := total f pilot rest
  have := f.mono (a := join pilot rest) (b := sample)
    (fun i h => Or.elim h (ps i) (rs i))
  omega

end LinearMatroid.ActiveSpan
