import Std

/-! Multiplicative charging for simultaneous loads in a dictionary of
rectangles. No condition on overlap. See ROUTE_LOAD.md. -/
namespace LinearMatroid.RouteLoad

variable {α β : Type} (hit : α → β → Bool) (B : Nat)

def mass (rs : List α) (es : List β) :=
  (rs.map fun r => (B+1) ^ es.countP (hit r)).sum

def touched (rs : List α) (es : List β) (e : β) :=
  mass hit B (rs.filter fun r => hit r e) es

theorem update (rs : List α) (es : List β) (e : β) :
    mass hit B rs (e::es) = mass hit B rs es + B * touched hit B rs es e := by
  unfold touched mass
  induction rs with
  | nil => simp
  | cons r rs ih =>
    cases h : hit r e <;>
      simp only [List.map_cons, List.sum_cons, List.countP_cons, h, List.filter_cons,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.pow_succ, Nat.mul_add,
        Nat.mul_one] <;> grind

theorem single (rs : List α) (es : List β) {r : α} (h : r ∈ rs) :
    (B+1) ^ es.countP (hit r) ≤ mass hit B rs es := by
  induction rs with
  | nil => contradiction
  | cons a rs ih =>
    change _ ≤ (B+1) ^ es.countP (hit a) + mass hit B rs es
    rcases List.mem_cons.mp h with rfl|m
    · omega
    · have := ih m; omega

/-- k times the increment is at most the old mass. -/
inductive Run (rs : List α) (k : Nat) : List β → Prop where
  | nil : Run rs k []
  | add {es e} : Run rs k es →
      k * (B * touched hit B rs es e) ≤ mass hit B rs es →
      Run rs k (e::es)

theorem growth (rs : List α) (k : Nat) {es : List β}
    (run : Run hit B rs k es) :
    k ^ es.length * mass hit B rs es ≤ (k+1) ^ es.length * rs.length := by
  induction run with
  | nil =>
    simp only [List.length_nil,Nat.pow_zero,Nat.one_mul]
    induction rs with
    | nil => simp [mass]
    | cons a rs ih =>
      change (B+1) ^ [].countP (hit a) + mass hit B rs [] ≤ rs.length + 1
      simp; omega
  | @add es e _ step ih =>
    rw [List.length_cons, Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, update, Nat.mul_add]
    calc
      _ ≤ k ^ es.length * (k * mass hit B rs es + mass hit B rs es) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left step _)
      _ = (k+1) * (k ^ es.length * mass hit B rs es) := by
        rw [← Nat.succ_mul, Nat.mul_left_comm]
      _ ≤ (k+1) * ((k+1) ^ es.length * rs.length) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [Nat.mul_left_comm, Nat.mul_assoc]

theorem budget (rs : List α) (k : Nat) {es : List β}
    (run : Run hit B rs k es) {r : α} (h : r ∈ rs) :
    k ^ es.length * (B+1) ^ es.countP (hit r) ≤ (k+1) ^ es.length * rs.length :=
  Nat.le_trans (Nat.mul_le_mul_left _ (single hit B rs es h)) (growth hit B rs k run)

variable {γ : Type} (incident : γ → β → Bool) (d : Nat)

def score (vs : List γ) (es : List β) :=
  (vs.map fun v => min d (es.countP (incident v))).sum

theorem gain (vs : List γ) (es : List β) (e : β) :
    score incident d vs es ≤ score incident d vs (e::es) ∧
    ∀ v ∈ vs, incident v e → es.countP (incident v) < d →
      score incident d vs es < score incident d vs (e::es) := by
  induction vs with
  | nil => simp [score]
  | cons x xs ih =>
    simp only [score,List.map_cons,List.sum_cons,List.countP_cons,List.mem_cons] at *
    refine ⟨by omega, ?_⟩
    intro v m h lt
    rcases m with rfl|m
    · rw [ite_eq_left h]; omega
    · have := ih.2 v m h lt; omega

theorem ceiling (vs : List γ) (es : List β) :
    score incident d vs es ≤ vs.length * d := by
  induction vs with
  | nil => simp [score]
  | cons v vs ih =>
    simp only [score,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

/-- Exhaustion gives one set of final weights that blocks every
unselected edge incident to every deficient vertex simultaneously. -/
theorem terminal (vs : List γ) (rs : List α) (k : Nat) (allowed : β → Prop) :
    ∃ es : List β, Run hit B rs k es ∧ es.Nodup ∧ (∀ e ∈ es, allowed e) ∧
      es.length ≤ vs.length * d ∧
      ∀ v ∈ vs, es.countP (incident v) < d → ∀ e, allowed e → incident v e → e ∉ es →
        mass hit B rs es < k * (B * touched hit B rs es e) := by
  suffices aux : ∀ j, ∀ xs : List β, Run hit B rs k xs → xs.Nodup →
      (∀ e ∈ xs, allowed e) → xs.length ≤ score incident d vs xs →
      vs.length * d ≤ j + score incident d vs xs →
      ∃ es : List β, Run hit B rs k es ∧ es.Nodup ∧ (∀ e ∈ es, allowed e) ∧
        es.length ≤ vs.length * d ∧
        ∀ v ∈ vs, es.countP (incident v) < d → ∀ e, allowed e → incident v e → e ∉ es →
          mass hit B rs es < k * (B * touched hit B rs es e) from
    aux (vs.length*d) [] .nil (by simp) (by simp) (by simp) (by omega)
  intro j
  induction j with
  | zero =>
    intro xs run nd ok len limit
    refine ⟨xs, run, nd, ok, by have := ceiling incident d vs xs; omega, ?_⟩
    intro v m lt e _ h _
    have := (gain incident d vs xs e).2 v m h lt
    have := ceiling incident d vs (e::xs)
    omega
  | succ j ih =>
    intro xs run nd ok len limit
    by_cases stop : ∀ v ∈ vs, xs.countP (incident v) < d → ∀ e, allowed e →
        incident v e → e ∉ xs → mass hit B rs xs < k * (B * touched hit B rs xs e)
    · exact ⟨xs,run,nd,ok,Nat.le_trans len (ceiling incident d vs xs),stop⟩
    simp only [Classical.not_forall,Nat.not_lt] at stop
    obtain ⟨v,m,lt,e,a,h,fresh,light⟩ := stop
    have := (gain incident d vs xs e).2 v m h (by omega)
    exact ih (e::xs) (.add run light) (List.nodup_cons.mpr ⟨fresh,nd⟩)
      (List.forall_mem_cons.mpr ⟨a,ok⟩) (by simp only [List.length_cons]; omega) (by omega)

/-- Transpose the sum of the weights hitting a matching. -/
theorem transpose (rs : List α) (es ms : List β) :
    (ms.map (touched hit B rs es)).sum =
      (rs.map fun r => (B+1) ^ es.countP (hit r) * ms.countP (hit r)).sum := by
  induction ms with
  | nil => induction rs with
    | nil => rfl
    | cons r rs ih => rw [List.map_cons, List.sum_cons, List.countP_nil, Nat.mul_zero, Nat.zero_add]; exact ih
  | cons e ms ih =>
    rw [List.map_cons, List.sum_cons, ih]
    clear ih
    unfold touched mass
    induction rs with
    | nil => simp
    | cons r rs ih =>
      cases h : hit r e <;> simp only [List.filter_cons, h, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, List.sum_cons, List.countP_cons,
        Nat.mul_add, Nat.mul_one] at ih ⊢ <;> omega

/-- Some rectangle hits a large fraction of any nonempty list of
heavy edges. Weights need never be represented as probabilities. -/
theorem many (rs : List α) (es ms : List β) (k : Nat) (ne : ms ≠ [])
    (heavy : ∀ e ∈ ms, mass hit B rs es < k * touched hit B rs es e) :
    ∃ r ∈ rs, ms.length < k * ms.countP (hit r) := by
  have lower : ms.length * mass hit B rs es < k * (ms.map (touched hit B rs es)).sum := by
    induction ms with
    | nil => contradiction
    | cons e ms ih =>
      obtain ⟨h,tail⟩ := List.forall_mem_cons.mp heavy
      rw [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons, Nat.mul_add]
      by_cases z : ms = []
      · subst ms; simpa using h
      · have := ih z tail; omega
  rw [transpose] at lower
  apply Classical.byContradiction
  intro no
  suffices k * (rs.map fun r => (B+1) ^ es.countP (hit r) * ms.countP (hit r)).sum ≤
      ms.length * mass hit B rs es from Nat.not_lt_of_ge this lower
  clear lower heavy
  induction rs with
  | nil => simp [mass]
  | cons r rs ih =>
    have bound : k * ms.countP (hit r) ≤ ms.length :=
      Nat.le_of_not_gt fun h => no ⟨r,by simp,h⟩
    have t := ih fun ⟨s,m,h⟩ => no ⟨s, List.mem_cons_of_mem _ m,h⟩
    simp only [mass,List.map_cons,List.sum_cons,Nat.mul_add] at t ⊢
    apply Nat.add_le_add _ t
    rw [Nat.mul_left_comm, Nat.mul_comm ms.length]
    exact Nat.mul_le_mul_left _ bound

end LinearMatroid.RouteLoad
