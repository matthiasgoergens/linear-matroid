import LinearMatroid.InversionMatch

/-! Local readouts of quota trees under coarse weight information. -/
namespace LinearMatroid.AffineHelpers
open InversionMatch
variable {α : Type} {M : Rank α} {b : α → Nat} {x y : α}

def refines (b : α → Nat) (p : Order α) :=
  ∀ i j, b i < b j → p.pos i < p.pos j

def clones (M : Rank α) (x y : α) :=
  ∀ S : Mask α, ¬S x → ¬S y → M.r (add x S) = M.r (add y S)

/-- If the later clone can win then the earlier clone must win,
even in another refinement of the same buckets. -/
theorem force {p q : Order α} (hp : refines b p) (hq : refines b q)
    (lt : b x < b y) (c : clones M x y) (w : win M q y) : win M p x := by
  let S := fun i => p.pos i < p.pos x
  have nx : ¬ S x := Nat.lt_irrefl _
  have ny : ¬ S y := Nat.not_lt_of_ge (Nat.le_of_lt (hp _ _ lt))
  have sub : Sub S (fun i => q.pos i < q.pos y) := by
    intro i hi
    have h : b i ≤ b x := Nat.le_of_not_gt fun e => Nat.lt_asymm hi (hp _ _ e)
    exact hq _ _ (Nat.lt_of_le_of_lt h lt)
  change M.r S < M.r (add x S)
  rw [c S nx ny]
  exact Rank.smaller sub w

def unsure (b : α → Nat) (M : Rank α) (x : α) :=
  (∃ p, refines b p ∧ win M p x) ∧ (∃ q, refines b q ∧ ¬win M q x)

theorem sameBucket (c : clones M x y) (a : unsure b M x) (d : unsure b M y) :
    b x = b y := by
  obtain ⟨⟨p,hp,w⟩,⟨q,hq,l⟩⟩ := a
  obtain ⟨⟨r,hr,v⟩,⟨s,hs,k⟩⟩ := d
  exact Nat.le_antisymm
    (Nat.le_of_not_gt fun h => k (force hs hp h (fun S i j => (c S j i).symm) w))
    (Nat.le_of_not_gt fun h => l (force hq hr h c v))

private theorem distinctMap (f : α → Nat) (xs : List α) (nd : xs.Nodup)
    (inj : ∀ i ∈ xs, ∀ j ∈ xs, f i = f j → i = j) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih b (fun i hi j hj => inj i (by simp [hi]) j (by simp [hj]))⟩
    intro h
    obtain ⟨y,hy,e⟩ := List.mem_map.mp h
    exact a ((inj y (by simp [hy]) x (by simp) e) ▸ hy)

/-- A list of ambiguous labels in a locally compressed group injects
into the fresh batches. The rank representation can be group specific. -/
theorem count (batch : α → Nat) (xs : List α) (nd : xs.Nodup)
    (distinct : ∀ i ∈ xs, ∀ j ∈ xs, b i = b j → i = j)
    (localRank : ∀ i ∈ xs, ∀ j ∈ xs, batch i = batch j → clones M i j)
    (amb : ∀ i ∈ xs, unsure b M i)
    (k : Nat) (bound : ∀ i ∈ xs, batch i < k) : xs.length ≤ k := by
  have inj : ∀ i ∈ xs, ∀ j ∈ xs, batch i = batch j → i = j :=
    fun i hi j hj e => distinct _ hi _ hj (sameBucket (localRank _ hi _ hj e) (amb _ hi) (amb _ hj))
  have h : (xs.map batch).Nodup := distinctMap batch xs nd inj
  have s : xs.map batch ⊆ List.range k := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    exact List.mem_range.mpr (bound _ hi)
  simpa using List.Nodup.length_le_of_subset h s

/-- Binary tree of exposed fair bits. The indices give the conditional
mean, expected number of bits read and second moment of the final mean.
Stop at a fixed cutoff or as soon as the local output is determined. -/
inductive Reveal (rate : Rat) : Rat → Rat → Rat → Prop
  | stop (p : Rat) : Reveal rate p 0 (p*p)
  | split {p q a b u v : Rat} (h : (p-q)*(p-q) ≤ 4*rate)
      (l : Reveal rate p a u) (r : Reveal rate q b v) :
      Reveal rate ((p+q)/2) (1+(a+b)/2) ((u+v)/2)

theorem stopped {rate p a u : Rat} (h : Reveal rate p a u) :
    u-p*p ≤ rate*a := by
  induction h with
  | stop => grind
  | split => grind

end LinearMatroid.AffineHelpers
