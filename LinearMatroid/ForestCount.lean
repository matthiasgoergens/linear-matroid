import LinearMatroid.SplitCode

namespace LinearMatroid.ForestCount
open ContactForest

def words : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (words k).map (false :: ·) ++ (words k).map (true :: ·)

theorem size (k : Nat) : (words k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [words, ih, Nat.pow_succ, Nat.mul_two]

theorem covers (l : List Bool) : l ∈ words l.length := by
  induction l with
  | nil => simp [words]
  | cons b l ih => cases b <;> simp [words, ih]

variable {α : Type} [DecidableEq α]

def unary (ends : List α) : List α → List Bool → List Bool
  | [], tail => tail
  | x :: xs, tail => List.replicate (ends.count x) true ++ false :: unary ends xs tail

private theorem total (vs ends : List α) :
    (vs.map (fun x => ends.count x)).sum = (ends.map (fun x => vs.count x)).sum := by
  induction ends with
  | nil => simp [List.map_const']
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    clear ih
    induction vs with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons, List.sum_cons, List.count_cons, beq_iff_eq] at *
      split <;> split <;> first | omega | grind

theorem length (ends vs : List α) (tail : List Bool) :
    (unary ends vs tail).length = vs.length +
      (ends.map (fun x => vs.count x)).sum + tail.length := by
  rw [← total]
  induction vs with
  | nil => simp [unary]
  | cons a l ih => simp [unary, ih]; omega

private theorem readOne (i j : Nat) (a b : List Bool)
    (h : List.replicate i true ++ false :: a = List.replicate j true ++ false :: b) :
    i = j ∧ a = b := by
  induction i generalizing j with
  | zero => cases j <;> simp_all [List.replicate_succ]
  | succ i ih =>
    cases j with
    | zero => simp [List.replicate_succ] at h
    | succ j =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
      exact ⟨congrArg Nat.succ (ih j h.2).1, (ih j h.2).2⟩

theorem readAll (u v xs : List α) (a b : List Bool)
    (h : unary u xs a = unary v xs b) :
    a = b ∧ ∀ x ∈ xs, u.count x = v.count x := by
  induction xs with
  | nil => exact ⟨h, by simp⟩
  | cons x xs ih =>
    simp only [unary] at h
    obtain ⟨eq, rest⟩ := readOne _ _ _ _ h
    obtain ⟨ab, more⟩ := ih rest
    exact ⟨ab, by simpa using And.intro eq more⟩

variable {n p : Nat}
abbrev Edges (n : Nat) := List (Fin n × Fin n)
def ends (f : Edges n) := f.map Prod.fst ++ f.map Prod.snd

/-- Different potentials are allowed for every transcript. The tie
order and the feasible forests for each basis must be public. -/
structure Record (n p : Nat) (feasible : (Fin n → Bool) → Edges n → Prop)
    (tie : Edges n → Nat) where
  basis : Fin n → Bool
  forest : Edges n
  small : forest.length ≤ n
  valid : feasible basis forest
  left : ∀ x ∈ forest.map Prod.fst, basis x = true
  right : ∀ x ∈ forest.map Prod.snd, basis x = false
  potential : Fin n → Int
  first : ∀ c, feasible basis c → weight potential c = weight potential forest →
    c ≠ forest → tie forest < tie c
  data : List Bool
  width : data.length = p

variable {ok : (Fin n → Bool) → Edges n → Prop} {tie : Edges n → Nat}


def code (r : Record n p ok tie) : List Bool :=
  (List.finRange n).map r.basis ++ unary (ends r.forest) (List.finRange n)
    (r.data ++ List.replicate (2*n - (ends r.forest).length) false)

theorem codeLength (r : Record n p ok tie) : (code r).length = 4*n + p := by
  unfold code
  rw [List.length_append, List.length_map, List.length_finRange]
  have one : (fun x : Fin n => (List.finRange n).count x) = fun _ => 1 := by
    funext x
    rw [(List.nodup_finRange n).count, ite_eq_left (List.mem_finRange x)]
  rw [length, one, List.map_const', List.sum_replicate_nat, List.length_finRange,
    List.length_append, r.width, List.length_replicate]
  have le : (ends r.forest).length ≤ 2*n := by
    simp only [ends, List.length_append, List.length_map]
    have := r.small
    omega
  rw [Nat.mul_one]
  omega

theorem recover (a b : Record n p ok tie) (eq : code a = code b) :
    a.basis = b.basis ∧ a.forest = b.forest ∧ a.data = b.data := by
  unfold code at eq
  obtain ⟨hb, rest⟩ := List.append_inj eq (by simp)
  have g := funext fun x => List.map_inj_left.mp hb x (List.mem_finRange x)
  obtain ⟨tail, deg⟩ := readAll _ _ _ _ _ rest
  refine ⟨g, ?_, List.append_inj_left tail (a.width.trans b.width.symm)⟩
  have both (x : Fin n) :
      (a.forest.map Prod.fst).count x = (b.forest.map Prod.fst).count x ∧
      (a.forest.map Prod.snd).count x = (b.forest.map Prod.snd).count x := by
    have d := deg x (List.mem_finRange x)
    simp only [ends, List.count_append] at d
    cases hx : a.basis x with
    | true =>
      have za := List.count_eq_zero_of_not_mem (a := x) (l := a.forest.map Prod.snd)
        (fun h => Bool.noConfusion (hx.symm.trans (a.right x h)))
      have zb := List.count_eq_zero_of_not_mem (a := x) (l := b.forest.map Prod.snd)
        (fun h => Bool.noConfusion (hx.symm.trans (g ▸ b.right x h)))
      omega
    | false =>
      have za := List.count_eq_zero_of_not_mem (a := x) (l := a.forest.map Prod.fst)
        (fun h => Bool.noConfusion (hx.symm.trans (a.left x h)))
      have zb := List.count_eq_zero_of_not_mem (a := x) (l := b.forest.map Prod.fst)
        (fun h => Bool.noConfusion (hx.symm.trans (g ▸ b.left x h)))
      omega
  have l := List.perm_iff_count.mpr (fun x => (both x).1)
  have r := List.perm_iff_count.mpr (fun x => (both x).2)
  rcases Nat.le_total (tie a.forest) (tie b.forest) with h|h
  · exact decode b.potential tie _ _ _ (g ▸ a.valid) b.first h l r
  · exact (decode a.potential tie _ _ _ (g ▸ b.valid) a.first h l.symm r.symm).symm

/-- The payload contains the edge separation levels and the root
bits. Its decoding property is a separate obligation. -/
theorem count {T : Type} (ts : List T) (nd : ts.Nodup)
    (recOf : T → Record n p ok tie)
    (read : ∀ a b, (recOf a).basis = (recOf b).basis →
      (recOf a).forest = (recOf b).forest → (recOf a).data = (recOf b).data → a = b) :
    ts.length ≤ 2^(4*n+p) := by
  have uniq : (ts.map (fun t => code (recOf t))).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ nd
    intro a b ne eq
    obtain ⟨g, f, d⟩ := recover (recOf a) (recOf b) eq
    exact ne (read a b g f d)
  have sub : ts.map (fun t => code (recOf t)) ⊆ words (4*n+p) := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    rw [← codeLength (recOf t)]
    exact covers _
  simpa [size] using uniq.length_le_of_subset sub

end LinearMatroid.ForestCount
