import LinearMatroid.ReverseForecast

/-! Forecast from the number of compatible completions in a fibre. -/
namespace LinearMatroid.VolumeForecast
open Classical ReverseForecast
noncomputable section
variable {α : Type}

def Exact (M : Rank α) (b : α → Nat) (S : Mask α) :=
  ∃ xs : List α, (∀ x, x ∈ xs) ∧
    (∀ x t, (∃ s, xs = s ++ x::t) → ∀ y ∈ t, y ≠ x ∧ b y ≤ b x) ∧
    (∀ x t, (∃ s, xs = s ++ x::t) → ∀ y, b y < b x → y ∈ t) ∧
    err S (takeItem M allItems) xs = 0

theorem clean {M : Rank α} {b : α → Nat} {S : Mask α}
    (h : Exact M b S) (T : Mask α) (x : α) : ¬ charged M S T b x := by
  obtain ⟨xs,full,w,e,z⟩ := h
  have l := simultaneous M S T b xs full w e
  rw [z] at l
  suffices ∀ ys : List α, x ∈ ys → sizeOfMask (charged M S T b) ys ≤ 0 →
      ¬ charged M S T b x from this xs (full x) l
  intro ys
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.mem_cons,sizeOfMask,tally] at *
    split <;> grind

/-- The span switches in the true bucket. -/
def Hit (M : Rank α) (C T : Mask α) (b : α → Nat) (x : α) :=
  up M x (fun y => C y ∨ (T y ∧ b y < b x)) ∧
  ¬ up M x (fun y => C y ∨ (T y ∧ y ≠ x ∧ b y ≤ b x))

theorem flexible {M : Rank α} {C T S R : Mask α} {b : α → Nat} {x : α}
    (tx : T x) (s : Exact M b S) (r : Exact M b R)
    (cs : off S T = C) (cr : off R T = C) (sx : S x) (rx : ¬ R x) :
    Hit M C T b x := by
  have a := clean s T x
  have d := clean r T x
  unfold charged context at a d
  rw [cs] at a
  rw [cr] at d
  unfold Hit
  exact ⟨Classical.byContradiction fun h => a ⟨tx,.inr ⟨sx,h⟩⟩, fun h => d ⟨tx,.inl ⟨rx,h⟩⟩⟩

def part (F : List (Mask α)) (x : α) (v : Bool) :=
  F.filter fun S => decide (S x) == v

theorem splitSize (F : List (Mask α)) (x : α) :
    (part F x true).length + (part F x false).length = F.length := by
  unfold part
  induction F with
  | nil => rfl
  | cons S F ih => by_cases a : S x <;> simp [a] at * <;> omega

theorem majority (F : List (Mask α)) (x : α) (m : Nat) (h : 2^(m+1) ≤ F.length) :
    ∃ v, 2^m ≤ (part F x v).length := by
  rw [Nat.pow_succ] at h
  have := splitSize F x
  by_cases a : 2^m ≤ (part F x true).length
  · exact ⟨true,a⟩
  exact ⟨false,by omega⟩

theorem capacity (ys : List α) (F : List (Mask α)) (nd : F.Nodup)
    (inj : ∀ S ∈ F, ∀ R ∈ F, (∀ x ∈ ys, S x ↔ R x) → S = R) :
    F.length ≤ 2^ys.length := by
  induction ys generalizing F with
  | nil =>
    cases F with
    | nil => simp
    | cons S F =>
      cases F with
      | nil => simp
      | cons R F =>
        have := inj S (by simp) R (by simp) (by simp)
        subst R
        simp at nd
  | cons x ys ih =>
    have bound (v : Bool) : (part F x v).length ≤ 2^ys.length := by
      apply ih _ (List.filter_sublist.nodup nd)
      intro S s R r a
      simp at s r
      apply inj S s.1 R r.1
      intro y h
      rcases List.mem_cons.mp h with eq|m
      · subst y
        have e := s.2.trans r.2.symm
        simpa using e
      exact a y m
    rw [List.length_cons,Nat.pow_succ,← splitSize F x]
    have := bound true
    have := bound false
    omega

/-- All differences between completions are confined to correct forecasts. -/
theorem volume (M : Rank α) (C T : Mask α) (b : α → Nat)
    (xs : List α) (full : ∀ x, T x → x ∈ xs)
    (F : List (Mask α)) (nd : F.Nodup)
    (ok : ∀ S ∈ F, Exact M b S ∧ off S T = C) :
    F.length ≤ 2^(xs.filter fun x => decide (Hit M C T b x)).length := by
  apply capacity _ _ nd
  intro S s R r h
  funext x
  apply propext
  obtain ⟨a,c⟩ := ok S s
  obtain ⟨d,e⟩ := ok R r
  by_cases tx : T x
  · have same (hit : Hit M C T b x) := h x (List.mem_filter.mpr ⟨full x tx,decide_eq_true hit⟩)
    exact ⟨fun sx => Classical.byContradiction fun nr =>
      nr ((same (flexible tx a d c e sx nr)).mp sx),
      fun rx => Classical.byContradiction fun ns =>
      ns ((same (flexible tx d a e c rx ns)).mpr rx)⟩
  have eq := congrFun (c.trans e.symm) x
  simpa [off,tx] using eq

/-- None is a hit. A miss prescribes a bit. Scale each leaf by 2^t. -/
def factor (p : Option Bool) (b : Bool) : Nat :=
  if p = none ∨ p = some b then 2 else 1

def cap : List (Option Bool) → List Bool → Nat
  | [], [] => 1
  | p::ps, b::bs => factor p b * cap ps bs
  | _, _ => 0

def mass : Nat → (List Bool → Nat) → Nat
  | 0, f => f []
  | n+1, f => mass n (fun bs => f (true::bs)) + mass n (fun bs => f (false::bs))

def misses (ps : List (Option Bool)) := (ps.filter Option.isSome).length

/-- A uniform completion has mean weight at most (3/4)^misses.
The sum and the leaf scaling together supply the denominator 4^t. -/
theorem weighted (ps : List (Option Bool)) (f : List Bool → Nat) (a : Nat)
    (h : ∀ bs, bs.length = ps.length → f bs ≤ a * cap ps bs) :
    mass ps.length f ≤ a * 3^misses ps * 4^(ps.length - misses ps) := by
  induction ps generalizing f a with
  | nil => simpa [mass,misses,cap] using h [] rfl
  | cons p ps ih =>
    have child (b : Bool) := ih (fun bs => f (b::bs)) (a * factor p b)
      (fun bs e => by simpa [cap,Nat.mul_assoc] using h (b::bs) (by simp [e]))
    rw [List.length_cons,mass]
    apply Nat.le_trans (Nat.add_le_add (child true) (child false))
    have le : misses ps ≤ ps.length := List.length_filter_le _ _
    cases p with
    | none =>
      rw [show misses (none::ps) = misses ps by simp [misses],
        show ps.length + 1 - misses ps = ps.length - misses ps + 1 by omega, Nat.pow_succ]
      simp only [factor,true_or,ite_true]
      grind
    | some b =>
      rw [show misses (some b::ps) = misses ps + 1 by simp [misses],
        Nat.add_sub_add_right,Nat.pow_succ]
      cases b <;> simp [factor] <;> grind

end
end LinearMatroid.VolumeForecast
