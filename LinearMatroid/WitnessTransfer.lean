import LinearMatroid.ExchangeCover

/-! Two simultaneous witnesses transfer prediction errors from local helpers. -/
namespace LinearMatroid.WitnessTransfer
open InversionMatch ExchangeCover SwapComponents Classical
variable {α : Type} {M : Rank α} {p q : Order α} {x y z : α} {R : α → α → Prop}

def dropAt (M : Rank α) (x y : α) (S : Mask α) :=
  M.r S < M.r (add x S) ∧ ¬ M.r (add y S) < M.r (add x (add y S))

def box (q p : Order α) (x : α) (j : Nat) : Mask α :=
  fun a => q.pos a < q.pos x ∧ p.pos a < j

def up (M : Rank α) (q p : Order α) (x : α) (j : Nat) :=
  M.r (box q p x j) < M.r (add x (box q p x j))

def low (M : Rank α) (q p : Order α) (x y : α) :=
  q.pos y < q.pos x ∧ p.pos x < p.pos y ∧ dropAt M x y (box q p x (p.pos y))

theorem step (h : q.pos y < q.pos x) (p : Order α) :
    box q p x (p.pos y + 1) = add y (box q p x (p.pos y)) := by
  funext a
  have eq : a = y ↔ p.pos a = p.pos y := ⟨fun e => e ▸ rfl, fun e => p.inj e⟩
  apply propext
  unfold box add
  by_cases e : a = y
  · subst a; simp [h]
  · have := mt eq.mpr e
    simp only [e, false_or]
    omega

theorem lowerExists (w : win M p x) (l : ¬win M q x) : ∃ y, low M q p x y := by
  have start : up M q p x (p.pos x) := Rank.smaller (fun _ h => h.2) w
  have stop : ¬up M q p x p.size := by
    have e : box q p x p.size = fun a => q.pos a < q.pos x := by
      funext a; simp [box,p.bound]
    unfold up; rw [e]; exact l
  suffices ∀ j, ¬up M q p x j → ∃ y, low M q p x y from this _ stop
  intro j
  induction j with
  | zero =>
    intro h
    exact False.elim (h (Rank.smaller (fun a b => False.elim (Nat.not_lt_zero _ b.2)) start))
  | succ j ih =>
    intro h
    by_cases u : up M q p x j
    · by_cases e : ∃ y, p.pos y = j ∧ q.pos y < q.pos x
      · obtain ⟨y,rfl,a⟩ := e
        have b : p.pos x < p.pos y := by
          have ne : p.pos x ≠ p.pos y := fun g => (Nat.ne_of_lt a) (congrArg q.pos (p.inj g).symm)
          apply Classical.byContradiction; intro bad
          apply h
          exact Rank.smaller (fun t v => Nat.lt_of_lt_of_le v.2 (by omega)) w
        unfold up at h
        rw [step a] at h
        exact ⟨y,a,b,u,h⟩
      · have eq : box q p x (j+1) = box q p x j := by
          funext a
          have ne : ¬(p.pos a = j ∧ q.pos a < q.pos x) := fun t => e ⟨a,t⟩
          apply propext; unfold box; omega
        unfold up at h; rw [eq] at h
        exact False.elim (h u)
    · exact ih u

theorem flipLow (d : low M q p x y) : low M p q y x := by
  obtain ⟨a,b,h⟩ := d
  refine ⟨b,a,?_⟩
  have eq : box p q y (q.pos x) = box q p x (p.pos y) := by
    funext t; exact propext and_comm
  rw [eq]
  let S := box q p x (p.pos y)
  have e : add y (add x S) = add x (add y S) := by funext t; simp [add,or_left_comm]
  change dropAt M x y S at h
  change dropAt M y x S
  unfold dropAt at *
  rw [e]
  have := M.step y (add x S)
  rw [e] at this
  have := M.step y S
  omega

theorem lowLoss (d : low M q p x y) : ¬win M q x :=
  fun w => d.2.2.2 (Rank.smaller (fun _ h => h.elim (fun e => e.symm ▸ d.1) And.left) w)

theorem lowUnique (a : low M q p x y) (b : low M q p x z) : y = z := by
  have le : ∀ {i j}, low M q p x i → low M q p x j → p.pos j ≤ p.pos i := by
    intro i j u v
    apply Nat.le_of_not_gt
    intro lt
    apply u.2.2.2
    rw [← step u.1]
    exact Rank.smaller (fun t h => ⟨h.1,Nat.lt_of_lt_of_le h.2 lt⟩) v.2.2.1
  exact p.inj (Nat.le_antisymm (le b a) (le a b))

def legal (R : α → α → Prop) (x y : α) (S : Mask α) :=
  ideal R S ∧ avail R S x ∧ avail R S y

theorem lowerLegal (hp : respects R p) (hq : respects R q) (d : low M q p x y) :
    legal R x y (box q p x (p.pos y)) := by
  refine ⟨fun i j h t => ⟨Nat.lt_trans (hq i j h) t.1,Nat.lt_trans (hp i j h) t.2⟩,
    ⟨fun h => Nat.lt_irrefl _ h.1,fun i h => ⟨hq i x h,Nat.lt_trans (hp i x h) d.2.1⟩⟩,
    fun h => Nat.lt_irrefl _ h.2,fun i h => ⟨Nat.lt_trans (hq i y h) d.1,hp i y h⟩⟩

theorem upperLegal (hp : respects R p) (hq : respects R q) (d : dot M p q x y)
    (ne : x ≠ y) : legal R x y (rect p q x (q.pos y)) := by
  have a := direction (transpose d) ne.symm
  have b := direction d ne
  refine ⟨fun i j h t => t.imp (Nat.lt_trans (hp i j h)) (Nat.lt_trans (hq i j h)),
    ⟨?_,fun i h => Or.inl (hp i x h)⟩,?_,fun i h => Or.inr (hq i y h)⟩ <;>
    unfold rect <;> omega

theorem upperDrop (d : dot M p q x y) : dropAt M x y (rect p q x (q.pos y)) := by
  unfold dot live at d
  rw [nextRect] at d
  exact d

theorem transfer (N : Rank α) (a : dropAt N x y (rect p q x (q.pos y)))
    (b : dropAt N x z (box q p x (p.pos z))) (hz : q.pos z < q.pos x) :
    win N p x ∧ ¬win N q x :=
  ⟨Rank.smaller (fun _ t => Or.inl t) a.1,
   fun w => b.2 (Rank.smaller (fun _ h => h.elim (fun e => e.symm ▸ hz) And.left) w)⟩

private theorem charge (c : α → Nat) (f : α → α) (xs ground : List α)
    (nd : xs.Nodup) (inj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b)
    (sub : ∀ x ∈ xs, f x ∈ ground) :
    (xs.map (fun x => c (f x))).sum ≤ (ground.map c).sum := by
  induction xs generalizing ground with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp (sub x (by simp))
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have h := ih (a++b) tail (fun i hi j hj => inj i (by simp [hi]) j (by simp [hj])) (by
      intro y hy
      have u := sub y (by simp [hy])
      have ne : f y ≠ f x := fun e => fresh ((inj y (by simp [hy]) x (by simp) e) ▸ hy)
      simpa [ne] using u)
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at *
    omega

/-- For each lost label pay either its helper error or the costs of two
witnesses. Each witness column is injective separately. -/
theorem budget (hp : respects R p) (hq : respects R q)
    (xs ground : List α) (nd : xs.Nodup) (full : ∀ x, x ∈ ground)
    (lost : ∀ x ∈ xs, win M p x ∧ ¬win M q x)
    (err left right : α → Nat) (unit : Nat)
    (pay : ∀ x y z, ¬win M p z → win M q y →
      p.pos x < p.pos y → q.pos y < q.pos x → p.pos x < p.pos z → q.pos z < q.pos x →
      legal R x y (rect p q x (q.pos y)) → legal R x z (box q p x (p.pos z)) →
      dropAt M x y (rect p q x (q.pos y)) → dropAt M x z (box q p x (p.pos z)) →
      unit ≤ err x + left y + right z) :
    unit * xs.length ≤ (ground.map err).sum + (ground.map left).sum + (ground.map right).sum := by
  let f := fun x => if h : ∃ y, dot M p q x y then choose h else x
  let g := fun x => if h : ∃ z, low M q p x z then choose h else x
  have a : ∀ x ∈ xs, dot M p q x (f x) := by
    intro x hx
    have e := existsDot (lost x hx).1 q
    simp only [f,dite_eq_left e]; exact choose_spec e
  have b : ∀ x ∈ xs, low M q p x (g x) := by
    intro x hx
    have e := lowerExists (lost x hx).1 (lost x hx).2
    simp only [g,dite_eq_left e]; exact choose_spec e
  have h := charge err id xs ground nd (fun _ _ _ _ e => e) (fun x _ => full x)
  have i := charge left f xs ground nd (fun x hx y hy e =>
    unique (transpose (a x hx)) (e.symm ▸ transpose (a y hy) : dot M q p (f x) y))
    (fun _ _ => full _)
  have j := charge right g xs ground nd (fun x hx y hy e =>
    lowUnique (flipLow (b x hx)) (e.symm ▸ flipLow (b y hy) : low M p q (g x) y))
    (fun _ _ => full _)
  refine Nat.le_trans ?_ (Nat.add_le_add (Nat.add_le_add h i) j)
  have point : ∀ x ∈ xs, unit ≤ err x + left (f x) + right (g x) := by
    intro x hx
    have d := a x hx
    have l := b x hx
    have w := source (transpose d)
    have ne : x ≠ f x := fun e => (lost x hx).2 (e.symm ▸ w)
    exact pay x _ _ (lowLoss (flipLow l)) w (direction (transpose d) ne.symm)
      (direction d ne) l.2.1 l.1 (upperLegal hp hq d ne) (lowerLegal hp hq l) (upperDrop d) l.2.2
  clear h i j a b nd lost
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have u := point x (by simp)
    have v := ih (fun t ht => point t (by simp [ht]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,id] at *
    omega



/-- Baseline for joint detection. a,b are helper acceptance conditional
on target win and loss respectively. t is marginal helper acceptance. -/
theorem baseline (a b t : Rat) (lo : 0 ≤ t)
    (between : (a ≤ t ∧ t ≤ b) ∨ (b ≤ t ∧ t ≤ a))
    (ha : a ≤ 1) (hb : b ≤ 1) :
    a*(1-b) - t*(1-t) ≤ max (a-b) 0 := by
  rcases between with h | h
  · have := Rat.mul_nonneg (show 0 ≤ t-a by grind) (show 0 ≤ 1-b by grind)
    have := Rat.mul_nonneg lo (show 0 ≤ b-t by grind)
    grind
  · have := Rat.mul_nonneg (show 0 ≤ a-t by grind) lo
    have := Rat.mul_nonneg (show 0 ≤ t-b by grind) (show 0 ≤ 1-a by
      grind)
    grind

end LinearMatroid.WitnessTransfer
