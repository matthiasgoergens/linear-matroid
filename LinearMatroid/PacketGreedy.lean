import LinearMatroid.Cover

namespace LinearMatroid.PacketGreedy
variable {α : Type}

/-- Slack of a submodular base vector. -/
structure Slack (α : Type) where
  val : Mask α → Nat
  sub (a b : Mask α) :
    val (fun x => a x ∧ b x) + val (fun x => a x ∨ b x) ≤ val a + val b

def needs (s : Slack α) (i j : α) : Prop :=
  ∀ a, s.val a = 0 → a i → a j

theorem closed (s : Slack α) (a b : Mask α) (ha : s.val a = 0) (hb : s.val b = 0) :
    s.val (fun x => a x ∧ b x) = 0 ∧ s.val (fun x => a x ∨ b x) = 0 := by
  have := s.sub a b
  omega

/-- Restrict to a tight interval. Tight dependencies between its
members are unchanged by contracting lo and deleting outside hi. -/
theorem clip (s : Slack α) (lo hi : Mask α) (hl : s.val lo = 0)
    (hh : s.val hi = 0) (sub : Sub lo hi) (i j : α) (hiI : hi i) (loJ : ¬ lo j)
    (localDep : ∀ a, Sub lo a → Sub a hi → s.val a = 0 → a i → a j) :
    needs s i j := by
  intro a tight ai
  have h := (closed s a hi tight hh).1
  have u := (closed s lo _ hl h).2
  have := localDep _ (fun _ e => Or.inl e)
    (fun x e => Or.elim e (sub x) (fun z => z.2)) u (Or.inr ⟨ai,hiI⟩)
  exact (this.resolve_left loJ).1

/-- If i needs no other member of the finite packet list, the
singleton is tight. Intersect one separating tight set per member. -/
theorem isolate (s : Slack α) (i : α) (xs : List α)
    (top : s.val (fun _ => True) = 0)
    (no : ∀ j ∈ xs, j ≠ i → ¬ needs s i j) :
    ∃ a, s.val a = 0 ∧ a i ∧ ∀ j ∈ xs, a j → j = i := by
  classical
  induction xs with
  | nil => exact ⟨_, top, trivial, by simp⟩
  | cons j xs ih =>
    obtain ⟨a,ha,ai,rest⟩ := ih (fun k h => no k (by simp [h]))
    by_cases e : j = i
    · exact ⟨a,ha,ai,by simp [e]; grind⟩
    have h := no j (by simp) e
    have ex : ∃ b, s.val b = 0 ∧ b i ∧ ¬ b j := by
      apply Classical.byContradiction
      exact fun he => h (fun b hb bi => Classical.byContradiction
        (fun bj => he ⟨b,hb,bi,bj⟩))
    obtain ⟨b,hb,bi,bj⟩ := ex
    refine ⟨_, (closed s a b ha hb).1, ⟨ai,bi⟩, ?_⟩
    intro k hk mem
    rcases List.mem_cons.mp hk with rfl | t
    · exact (bj mem.2).elim
    · exact rest k t mem.1

/-- If i has no incident dependency it splits off. The second
hypothesis is the singleton test in the complemented tight family. -/
theorem split (s : Slack α) (i : α)
    (one : s.val (fun x => x = i) = 0) (rest : s.val (fun x => x ≠ i) = 0)
    (a : Mask α) (absent : ¬ a i) : s.val (add i a) = s.val a := by
  have h := s.sub (fun x => x = i) a
  have k := s.sub (fun x => x ≠ i) (add i a)
  have eq : (fun x => x ≠ i ∧ add i a x) = a := by
    funext x
    unfold add
    apply propext
    grind
  rw [eq] at k
  unfold add at *
  omega

/-- Sum of the children's potential factors is bounded by the
largest factor times two per other child. -/
theorem telescope (h : Nat) (xs : List Nat) (cap : ∀ x ∈ xs, x ≤ h) :
    h + xs.sum + 1 ≤ (h+1) * 2^xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := cap x (by simp)
    have b := ih (fun y hy => cap y (by simp [hy]))
    rw [List.sum_cons, List.length_cons, Nat.pow_succ, ← Nat.mul_assoc]
    omega

end LinearMatroid.PacketGreedy
