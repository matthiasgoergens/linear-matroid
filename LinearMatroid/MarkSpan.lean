import LinearMatroid.Restart

/-! Reorder across marks using the span of the previously scanned
labels modulo the common basis. -/
namespace LinearMatroid.MarkSpan
open InversionMatch DotCells Restart Freeze HiddenHierarchy
variable {α : Type} {A B R : Rank α} {p q t : Order α} {x y : α}

def Dominates (R A : Rank α) :=
  ∀ U V, Sub U V → A.r V + R.r U ≤ R.r V + A.r U

def base (Y : Mask α) (q : Order α) (y : α) := join Y (pref q (q.pos y))

def Ready (R : Rank α) (Y : Mask α) (q t : Order α) :=
  ∀ y, Y y → ∀ u, t.pos u < t.pos y →
    R.r (add u (base Y q y)) ≤ R.r (base Y q y)

/-- After a prefix, adding all remaining Q winners increases both
ranks equally. Scan those winners in Q order. -/
theorem fill (dom : Dominates R A) (Y : Mask α) (eq : Y = win A q)
    (j : Nat) :
    A.r (join Y (pref q j)) + R.r (pref q j) =
    R.r (join Y (pref q j)) + A.r (pref q j) := by
  let D (i : Nat) : Mask α := fun a => (Y a ∧ q.pos a < i) ∨ q.pos a < j
  have step (i : Nat) : A.r (D i) + R.r (pref q j) =
      R.r (D i) + A.r (pref q j) := by
    induction i with
    | zero =>
      rw [show D 0 = pref q j by funext a; simp [D,pref]]
      omega
    | succ i ih =>
      by_cases h : ∃ u, Y u ∧ q.pos u = i ∧ j ≤ i
      · obtain ⟨u,hu,rfl,ji⟩ := h
        have d : D (q.pos u + 1) = add u (D (q.pos u)) := by
          funext a
          have ne : a = u ↔ q.pos a = q.pos u := ⟨fun h => h ▸ rfl,q.inj⟩
          simp only [D,add]
          by_cases e : a = u
          · simp [e,hu]
          have := mt ne.mpr e
          apply propext
          by_cases ha : Y a <;> simp [ha,e] <;> omega
        have a : A.r (D (q.pos u)) < A.r (add u (D (q.pos u))) := by
          rw [eq] at hu
          apply Rank.smaller _ hu
          intro z hz
          unfold D at hz
          omega
        have := dom (D (q.pos u)) (add u (D (q.pos u))) (fun _ => Or.inr)
        have := R.step u (D (q.pos u))
        rw [d]
        omega
      · rw [show D (i+1) = D i by
          funext a
          have := fun ha hi hj => h ⟨a,ha,hi,hj⟩
          simp only [D]
          apply propext
          by_cases ha : Y a
          · have bad : ¬(q.pos a = i ∧ j ≤ i) := fun b => this ha b.1 b.2
            simp [ha]; omega
          simp [ha]]
        exact ih
  simpa only [show D q.size = join Y (pref q j) by
    funext a; simp [D,join,pref,q.bound]] using step q.size

theorem span (xs : List α) (full : ∀ a, a ∈ xs)
    (Y : Mask α) (ready : Ready R Y q t) (hy : Y y) :
    R.r (join (base Y q y) (pref t (t.pos y))) = R.r (base Y q y) := by
  have z (l : List α) :
      tally (LocalOrder.pick R (base Y q y) (pref t (t.pos y))) l = 0 := by
    induction l with
    | nil => rfl
    | cons u l ih =>
      have no : ¬ LocalOrder.pick R (base Y q y) (pref t (t.pos y)) u l :=
        fun a => Nat.not_lt_of_ge (ready y hy u a.1)
          (Rank.smaller (fun _ => Or.inl) a.2)
      simp [tally,no,ih]
  have := LocalOrder.total R (base Y q y) (pref t (t.pos y)) xs
  rw [z,Nat.add_zero,show LocalOrder.pool (base Y q y) (pref t (t.pos y)) xs =
      join (base Y q y) (pref t (t.pos y)) by
    funext a; simp [LocalOrder.pool,seen,full,join]] at this
  exact this.symm

theorem transfer (xs : List α) (full : ∀ a, a ∈ xs)
    (da : Dominates R A) (db : Dominates R B) (same : win A q = win B q)
    (ready : Ready R (win A q) q t) (d : dot A t q x y) (ne : x ≠ y) :
    dot B t q x y := by
  have hy := source (transpose d)
  have xy := direction (transpose d) ne.symm
  let U := pref q (q.pos y)
  let V := join (base (win A q) q y) (pref t (t.pos y))
  have eq (M : Rank α) (dom : Dominates R M) (e : win A q = win M q) :
      M.r V + R.r U = R.r V + M.r U := by
    have a := fill dom (win A q) e (q.pos y)
    have b := span xs full _ ready hy
    have c := mono M xs full (A := base (win A q) q y) (B := V) (fun _ => Or.inl)
    have f := dom U V (fun _ h => Or.inl (Or.inr h))
    unfold V U base at *
    omega
  have a := eq A da rfl
  have b := eq B db same
  have both (j : Nat) (jl : q.pos y ≤ j) (jh : j ≤ q.pos y + 1) :
      live A t q x j ↔ live B t q x j := by
    let D := rect t q x j
    have ud : Sub U D := fun _ h => Or.inr (Nat.lt_of_lt_of_le h jl)
    have dv : Sub (add x D) V := by
      intro z hz
      rcases hz with rfl | e | e
      · exact Or.inr xy
      · exact Or.inr (Nat.lt_trans e xy)
      by_cases h : z = y
      · subst z; exact Or.inl (Or.inl hy)
      have nq : q.pos z ≠ q.pos y := fun s => h (q.inj s)
      exact Or.inl (Or.inr (show q.pos z < q.pos y by omega))
    have dx : Sub D (add x D) := fun _ => Or.inr
    have := da _ _ ud
    have := da _ _ dx
    have := da _ _ dv
    have := db _ _ ud
    have := db _ _ dx
    have := db _ _ dv
    change A.r D < A.r (add x D) ↔ B.r D < B.r (add x D)
    omega
  exact ⟨(both _ (by omega) (by omega)).mp d.1,
    fun e => d.2 ((both _ (by omega) (by omega)).mpr e)⟩


/-- Every original X label retained by the new order gets a partner. -/
theorem matchWinner (xs : List α) (full : ∀ a, a ∈ xs)
    (S : Supports A p) (T : Supports B q)
    (da : Dominates R A) (db : Dominates R B) (same : win A q = win B q)
    (ready : Ready R (win A q) q t)
    (before : ∀ u v, t.pos u < t.pos v → p.pos u < p.pos v ∨ q.pos u < q.pos v)
    (wx : win A p x) (keep : win A t x) (lose : ¬ win A q x) :
    ∃ z, dot A t q x z ∧ win A q z ∧ win B q z ∧
      p.pos x < p.pos z ∧ q.pos z < q.pos x ∧
      (∀ c, Respects S q c → c x → c z) ∧
      (∀ c, Respects T p c → c z → c x) ∧
      (∀ a, dot A t q a z → a = x) := by
  obtain ⟨z,d⟩ := existsDot keep q
  have wz := source (transpose d)
  have ne : x ≠ z := fun e => lose (e.symm ▸ wz)
  have b := transfer xs full da db same ready d ne
  have qz := direction d ne
  have pz : p.pos x < p.pos z := by
    rcases before x z (direction (transpose d) ne.symm) with e|e <;> omega
  refine ⟨z,d,wz,source (transpose b),pz,qz,
    fun c hc => Restart.row xs full S c hc before d wx,?_,
    fun a h => unique (transpose h) (transpose d)⟩
  intro c hc cz
  apply dotCell xs full T c _ (transpose b) cz
  intro u v hv tu
  apply hc u v hv
  have := T.early u v hv
  rcases before u v tu with e|e <;> omega

end LinearMatroid.MarkSpan
