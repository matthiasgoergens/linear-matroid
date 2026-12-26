import LinearMatroid.Noisy

/-! A uniform gap in the fan-ins visible at bounded depth.
See WIRE_GAP.md. -/
namespace LinearMatroid.WireGap
variable {α : Type}

def degree (ch : α → List α) (x : α) := (ch x).length

/-- Stop at high fan-in. Test only the descendants of small gates. -/
def bad (ch : α → List α) (U : Nat → Nat) (d : Nat) : Nat → α → Bool
  | 0, _ => false
  | h+1, x =>
    if degree ch x ≤ d then decide (0 < (ch x).countP (bad ch U d h))
    else decide (degree ch x < U d)

def low (ch : α → List α) (a : Nat) (x : α) := decide (degree ch x ≤ a)

def frontier (ch : α → List α) (a : Nat) : List α → List α
  | [] => []
  | x::xs => (if degree ch x ≤ a then ch x else []) ++ frontier ch a xs

theorem volume (ch : α → List α) (a : Nat) (xs : List α) :
    (frontier ch a xs).length ≤ a * xs.length := by
  induction xs with
  | nil => simp [frontier]
  | cons x xs ih =>
    simp only [frontier, List.length_append, List.length_cons, Nat.mul_succ]
    split <;> simp_all [degree] <;> omega

theorem charge (ch : α → List α) (U : Nat → Nat) (d a b h : Nat)
    (ad : a ≤ d) (db : d < b) (ub : U d ≤ b) (xs : List α) :
    xs.countP (bad ch U d (h+1)) + xs.countP (low ch a) ≤ xs.countP (low ch b) +
      (frontier ch a xs).countP (bad ch U d h) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons,frontier,List.countP_append]
    rw [bad]
    unfold low at *
    simp only [decide_eq_true_eq]
    by_cases small : degree ch x ≤ a
    · simp only [small,Nat.le_trans small ad,show degree ch x ≤ b by omega,
        ↓reduceIte,decide_eq_true_eq]
      split <;> omega
    · simp only [small,↓reduceIte,List.countP_nil]
      by_cases mid : degree ch x ≤ b
      · simp only [mid,↓reduceIte]; split <;> split <;> omega
      · simp [mid,show ¬ degree ch x ≤ d by omega,show ¬ degree ch x < U d by omega]
        omega

def endAt (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => a
  | i+1 => f (endAt f a i)

/-- At least one of k successive disjoint bands is light. -/
theorem band (f : Nat → Nat) (inc : ∀ i, i < f i)
    (g : Nat → Nat) (n : Nat) (cap : ∀ i, g i ≤ n)
    (a k : Nat) (pos : 0 < k) :
    ∃ j, a ≤ j ∧ f j ≤ endAt f a k ∧ k * g (f j) ≤ k * g j + n := by
  have mono : ∀ i l, i ≤ l → endAt f a i ≤ endAt f a l := by
    intro i l le
    induction le with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (inc _))
  apply Classical.byContradiction
  intro no
  have step (i : Nat) (lt : i < k) :
      k * g (endAt f a i) + (n+1) ≤ k * g (endAt f a (i+1)) := by
    have notle : ¬ k * g (f (endAt f a i)) ≤ k * g (endAt f a i) + n :=
      fun h => no ⟨_,mono 0 i (Nat.zero_le _),mono (i+1) k lt,h⟩
    rw [endAt]
    omega
  have bound : ∀ i ≤ k, i*(n+1) ≤ k * g (endAt f a i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro le
      rw [Nat.succ_mul]
      exact Nat.le_trans (Nat.add_le_add_right (ih (by omega)) _) (step i le)
  have := Nat.le_of_mul_le_mul_left (bound k (Nat.le_refl _)) pos
  have := cap (endAt f a k)
  omega

/-- The upper bound is independent of the graph and the root list.
No growth restriction is imposed on U. The same d works at all levels. -/
theorem gap (U : Nat → Nat) (h a k : Nat) (ha : 0 < a) (hk : 0 < k) :
    ∃ M, a < M ∧ ∀ (ch : α → List α) (xs : List α),
      ∃ d, a ≤ d ∧ d < M ∧ U d ≤ M ∧ k * xs.countP (bad ch U d h) ≤ xs.length := by
  induction h generalizing a k with
  | zero =>
    refine ⟨a+U a+1,by omega,fun ch xs => ⟨a,by omega,by omega,by omega,?_⟩⟩
    have : xs.countP (bad ch U a 0) = 0 := by
      induction xs <;> simp [bad, *]
    simp [this]
  | succ h ih =>
    have sub (j : Nat) := ih (j+1) ((2*k)*(j+1)) (by omega)
      (Nat.mul_pos (by omega) (by omega))
    let f := fun j => Classical.choose (sub j)
    have inc (j : Nat) : j < f j :=
      Nat.lt_trans (Nat.lt_succ_self _) (Classical.choose_spec (sub j)).1
    let M := endAt f a (2*k)
    have grow (i : Nat) : a ≤ endAt f a i := by
      induction i with
      | zero => exact Nat.le_refl _
      | succ i prev => exact Nat.le_trans prev (Nat.le_of_lt (inc _))
    have big : a < M := by
      unfold M
      obtain ⟨i,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show 2*k ≠ 0 by omega)
      rw [eq,endAt]
      exact Nat.lt_of_le_of_lt (grow _) (inc _)
    refine ⟨M,big,?_⟩
    intro ch xs
    obtain ⟨j,aj,top,light⟩ := band f inc (fun i => xs.countP (low ch i))
      xs.length (fun _ => List.countP_le_length) a (2*k) (by omega)
    obtain ⟨d,jd,df,ub,small⟩ := (Classical.choose_spec (sub j)).2 ch (frontier ch j xs)
    change d < f j at df
    change U d ≤ f j at ub
    refine ⟨d,by omega,Nat.lt_of_lt_of_le df top,Nat.le_trans ub top,?_⟩
    have chg := Nat.mul_le_mul_left (2*k) (charge ch U d j (f j) h (by omega) df ub xs)
    rw [Nat.mul_add,Nat.mul_add] at chg
    have le := Nat.le_trans small (volume ch j xs)
    rw [Nat.mul_right_comm, Nat.mul_comm _ (j+1)] at le
    have lim := Nat.le_of_mul_le_mul_left
      (Nat.le_trans le (Nat.mul_le_mul_right xs.length (Nat.le_succ j))) (Nat.succ_pos j)
    simp only [Nat.mul_assoc] at chg light lim
    omega

end LinearMatroid.WireGap

namespace LinearMatroid.WireGap
variable {α : Type}

/-- The low branches terminate at inputs (including gates with no
predecessors). A high gate becomes an opaque term, counted separately
by its identity in the original DAG. -/
def leaves (ch : α → List α) (d : Nat) : Nat → α → Nat
  | 0, _ => 1
  | h+1, x =>
    if (ch x).isEmpty then 1 else
    if degree ch x ≤ d then ((ch x).map (leaves ch d h)).sum else 0

theorem sparse (ch : α → List α) (d h : Nat) (hd : 0 < d) (x : α) :
    leaves ch d h x ≤ d^h := by
  induction h generalizing x with
  | zero => simp [leaves]
  | succ h ih =>
    rw [leaves]
    split
    · exact Nat.pow_pos hd
    split
    · rename_i small
      have aux (xs : List α) : (xs.map (leaves ch d h)).sum ≤ d^h * xs.length := by
        induction xs with
        | nil => simp
        | cons y ys prev =>
          simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
          have := ih y
          omega
      rw [Nat.pow_succ]
      exact Nat.le_trans (aux _) (Nat.mul_le_mul_left _ small)
    · exact Nat.zero_le _

/-- Every cut on a good output is at the upper threshold. -/
inductive Visible (ch : α → List α) (d : Nat) : Nat → α → α → Prop
  | here {h x} : Visible ch d (h+1) x x
  | down {h x y z} : degree ch x ≤ d → y ∈ ch x →
    Visible ch d h y z → Visible ch d (h+1) x z

theorem expensive {ch : α → List α} {U : Nat → Nat} {h d : Nat} {x z : α}
    (path : Visible ch d h x z) (ok : bad ch U d h x = false)
    (cut : d < degree ch z) : U d ≤ degree ch z := by
  induction path with
  | here => simpa [bad,Nat.not_le.mpr cut] using ok
  | @down h x y z le mem _ ih =>
    simp [bad,le] at ok
    exact ih (ok _ mem) cut

/-- w nominees after suspending H. The approximation can cost r
additional wrong labels. The last hypothesis follows from the wire
count by choosing the gap above 8 C times the growth factor. -/
theorem profit (n d z w H r e : Nat) (counts : Nat → Nat)
    (start : counts 0 = 0)
    (step : ∀ j, j < d+1 → counts (j+1) ≤ 97*counts j + z)
    (covered : n ≤ 4*counts (d+1))
    (best : z+96*H ≤ w) (wrong : e ≤ H+r)
    (tiny : 8 * 97^(d+1) * r ≤ n) :
    12*n + 97^(d+1) * (96*e) ≤ 97^(d+1) * w := by
  have score := Noisy.score counts (d+1) z start step
  have paid := Nat.mul_le_mul_left (97^(d+1)) best
  have lost := Nat.mul_le_mul_left (97^(d+1)) wrong
  rw [Nat.mul_add, Nat.mul_left_comm _ 96] at paid
  rw [Nat.mul_add] at lost
  rw [Nat.mul_left_comm _ 96]
  rw [Nat.mul_assoc] at tiny
  omega

end LinearMatroid.WireGap
