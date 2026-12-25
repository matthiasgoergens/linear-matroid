import LinearMatroid.RankSlack

/-! Compatibility of arbitrary hereditary tests on hulls. -/
namespace LinearMatroid.TreePeel
variable {α ι : Type} (C : ι → Mask α) (root : ι → α)
  (ok : ι → Mask α → Prop)

inductive Reach (L : List ι) (x : α) : α → Prop
  | start : Reach L x x
  | step {y z} (i : ι) : i ∈ L → C i y → C i z → Reach L x y → Reach L x z

def Fits (L : List ι) := ∃ A : ι → Mask α,
  (∀ i ∈ L, Sub (C i) (A i) ∧ ok i (A i)) ∧
  ∀ i ∈ L, ∀ j ∈ L, ∀ x, A i x → A j x → Sub (A i) (A j) ∨ Sub (A j) (A i)

def Free (L : List ι) := ∃ i ∈ L, ok i (Reach C L (root i))

variable {C root ok} {L : List ι}

theorem restrictFit (h : Fits C ok L) {T : List ι} (sub : T ⊆ L) : Fits C ok T := by
  obtain ⟨A,a,b⟩ := h
  exact ⟨A,fun i u => a i (sub u),fun i u j v => b i (sub u) j (sub v)⟩

private theorem maximal (A : ι → Mask α) (ne : L ≠ []) :
    ∃ i ∈ L, ∀ j ∈ L, Sub (A i) (A j) → Sub (A j) (A i) := by
  induction L with
  | nil => contradiction
  | cons x t ih =>
    by_cases ht : t = []
    · subst t; exact ⟨x,by simp,by simp [Sub]⟩
    obtain ⟨i,hi,h⟩ := ih ht
    by_cases p : Sub (A i) (A x)
    · refine ⟨x,by simp,fun j hj s => ?_⟩
      rcases List.mem_cons.mp hj with rfl|m
      · exact s
      exact fun z a => p z (h j m (fun y b => s y (p y b)) z a)
    exact ⟨i,by simp [hi],fun j hj s => by
      rcases List.mem_cons.mp hj with rfl|m
      · contradiction
      exact h j m s⟩

theorem peel (inside : ∀ i, C i (root i))
    (down : ∀ i S T, Sub S T → ok i T → ok i S)
    (h : Fits C ok L) (ne : L ≠ []) : Free C root ok L := by
  obtain ⟨A,a,b⟩ := h
  obtain ⟨i,hi,h⟩ := maximal A ne
  refine ⟨i,hi,down i _ _ ?_ (a i hi).2⟩
  intro z r
  induction r with
  | start => exact (a i hi).1 _ (inside i)
  | step j m u v _ ih =>
    have s := (a j m).1
    exact ((b i hi j m _ ih (s _ u)).elim (h j m) id) _ (s _ v)

theorem install (inside : ∀ i, C i (root i)) {i : ι}
    (down : ∀ j S T, Sub S T → ok j T → ok j S)
    (good : ok i (Reach C L (root i))) [DecidableEq ι]
    (rest : Fits C ok (L.erase i)) : Fits C ok L := by
  obtain ⟨A,a,b⟩ := rest
  let R (j : ι) := Reach C L (root j)
  have cover (j) (m : j ∈ L) : Sub (C j) (R j) :=
    fun _ u => .step j m (inside j) u .start
  have extend {j k x} (u : R j x) (v : R k x) : Sub (R j) (R k) := by
    have back : R k (root j) := by
      unfold R at *
      induction u with
      | start => exact v
      | step l m y z _ ih => exact ih (.step l m z y v)
    intro z r
    unfold R at *
    induction r with
    | start => exact back
    | step l m y w _ ih => exact .step l m y w ih
  let B (j : ι) : Mask α := fun x => R j x ∧ (j ≠ i → A j x)
  have mem {j} (m : j ∈ L) (n : j ≠ i) : j ∈ L.erase i :=
    (List.mem_erase_of_ne n).mpr m
  refine ⟨B,?_,?_⟩
  · intro j m
    refine ⟨fun x u => ⟨cover j m x u,fun n => (a j (mem m n)).1 x u⟩,?_⟩
    by_cases e : j = i
    · subst j
      have eq : B i = R i := by funext x; simp [B]
      rw [eq]; exact good
    exact down j _ _ (fun _ w => w.2 e) (a j (mem m e)).2
  intro j m k n x u v
  have jk := extend u.1 v.1
  have kj := extend v.1 u.1
  by_cases ej : j = i
  · exact .inr fun z w => ⟨kj z w.1,fun f => (f ej).elim⟩
  by_cases ek : k = i
  · exact .inl fun z w => ⟨jk z w.1,fun f => (f ek).elim⟩
  rcases b j (mem m ej) k (mem n ek) x (u.2 ej) (v.2 ek) with p|p
  · exact .inl fun z w => ⟨jk z w.1,fun _ => p z (w.2 ej)⟩
  exact .inr fun z w => ⟨kj z w.1,fun _ => p z (w.2 ek)⟩

/-- Any failed nonempty sublist is an obstruction. Otherwise any
sequence of admissible removals succeeds. -/
theorem criterion (inside : ∀ i, C i (root i))
    (down : ∀ i S T, Sub S T → ok i T → ok i S) :
    Fits C ok L ↔ ∀ T : List ι, T ⊆ L → T ≠ [] → Free C root ok T := by
  classical
  constructor
  · exact fun h _ s => peel inside down (restrictFit h s)
  suffices ∀ n : Nat, ∀ U : List ι, U.length ≤ n →
      (∀ T : List ι, T ⊆ U → T ≠ [] → Free C root ok T) → Fits C ok U from
    this L.length L (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro U h _
    have e : U = [] := by simpa using h
    subst U; exact ⟨C,by simp⟩
  | succ n ih =>
    intro U h f
    by_cases e : U = []
    · subst U; exact ⟨C,by simp⟩
    obtain ⟨i,m,g⟩ := f U (fun _ a => a) e
    apply install inside down g
    apply ih
    · rw [List.length_erase_of_mem m]; omega
    exact fun T s => f T (fun _ a => List.erase_subset (s a))

/-- Different requests may come from different orders, with different
closure times, cutoffs and budgets. -/
theorem times (inside : ∀ i, C i (root i))
    (p : ι → α → Nat) (t k : ι → Nat) :
    Fits C (fun i S => ¬ RankSlack.Later (p i) S (t i) (k i + 1)) L ↔
      ∀ T : List ι, T ⊆ L → T ≠ [] →
        ∃ i ∈ T, ¬ RankSlack.Later (p i) (Reach C T (root i)) (t i) (k i + 1) :=
  criterion inside (fun _ _ _ s h a => h (RankSlack.enlarge s a))

end LinearMatroid.TreePeel
