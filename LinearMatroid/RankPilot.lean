import Std

/-! Remove a small witness on each failed random test. The count of
still failing good tests decreases, and sampling one consumes hidden budget. -/
namespace LinearMatroid.RankPilot
variable {σ ι α : Type}

def total (xs : List ι) (f : ι → Nat) := (xs.map f).sum

/-- Sum a one-step inequality, keeping the loss on the left. -/
theorem collect (xs : List ι) (v cost : ι → Nat) (a b : Nat)
    (step : ∀ i ∈ xs, a * v i + cost i ≤ b) :
    a * total xs v + total xs cost ≤ xs.length * b := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := step x (by simp)
    specialize ih (fun i hi => step i (by simp [hi]))
    unfold total at *
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.add_mul,
      Nat.one_mul]
    omega

/-- Sum of final miss counts over all ordered tapes with replacement. -/
def tapes (xs : List ι) (step : σ → ι → σ) (miss : σ → Nat) : Nat → σ → Nat
  | 0, s => miss s
  | t+1, s => total xs fun i => tapes xs step miss t (step s i)

theorem decreasing (xs : List ι) (step : σ → ι → σ) (miss : σ → Nat)
    (mono : ∀ s i, i ∈ xs → miss (step s i) ≤ miss s) (t : Nat) (s : σ) :
    tapes xs step miss t s ≤ xs.length ^ t * miss s := by
  induction t generalizing s with
  | zero => simp [tapes]
  | succ t ih =>
    have h := collect xs (fun i => tapes xs step miss t (step s i)) (fun _ => 0)
      1 (xs.length ^ t * miss s) (fun i hi => by
        simp only [Nat.one_mul, Nat.add_zero]
        exact Nat.le_trans (ih _) (Nat.mul_le_mul_left _ (mono s i hi)))
    rw [tapes, Nat.pow_succ, Nat.mul_comm (xs.length ^ t), Nat.mul_assoc]
    omega

/-- After t uniform draws, t times the expected remaining misses is
at most the number of slots times the initial hidden budget. -/
theorem pilot (xs : List ι) (step : σ → ι → σ) (miss budget : σ → Nat)
    (mono : ∀ s i, i ∈ xs → miss (step s i) ≤ miss s)
    (charge : ∀ s, total xs (fun i => budget (step s i)) + miss s ≤ xs.length * budget s)
    (t : Nat) (s : σ) :
    t * tapes xs step miss t s ≤ xs.length ^ t * (xs.length * budget s) := by
  induction t generalizing s with
  | zero => simp
  | succ t ih =>
    let m := xs.length
    let v := fun i => tapes xs step miss t (step s i)
    have aux (ys : List ι) :
        t * total ys v ≤ m^(t+1) * total ys (fun i => budget (step s i)) := by
      induction ys with
      | nil => simp [total]
      | cons i ys h =>
        simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at *
        have u := ih (step s i)
        rw [Nat.pow_succ, Nat.mul_assoc]
        exact Nat.add_le_add u h
    have low := Nat.mul_le_mul_left (m^(t+1)) (charge s)
    rw [Nat.mul_add] at low
    have up := decreasing xs step miss mono (t+1) s
    change (t+1) * total xs v ≤ m^(t+1) * (xs.length * budget s)
    change total xs v ≤ m^(t+1) * miss s at up
    rw [Nat.add_mul, Nat.one_mul]
    have := aux xs
    omega

/-- A pointwise charge when a witness meets the remaining hidden keys. -/
theorem chargeStep (xs : List ι) (cost : ι → Nat) (b : Nat) (hit : ι → Bool)
    (h : ∀ i ∈ xs, cost i + (hit i).toNat ≤ b) :
    total xs cost + total xs (fun i => (hit i).toNat) ≤ xs.length * b := by
  simpa using collect xs cost (fun i => (hit i).toNat) 1 b (by simpa using h)

/-- The state contains recorded cheap labels. A safe envelope need
not itself be a list of labels confirmed cheap. -/
structure Rule (α : Type) where
  ok : List α → Prop
  down : ∀ r s, r ⊆ s → ok s → ok r
  safe : List α → α → Prop
  sound : ∀ r s, ok r → (∀ x ∈ s, safe r x) → ok s
  left : List α → Nat
  progress : ∀ r x, ok r → ¬safe r x → ok (x::r) → left (x::r) < left r

/-- A test trace stops on rejection or when no remaining cheap label
escapes the envelope. Each step needs one extremum. -/
inductive Trace (R : Rule α) (cheap : List α) : List α → List α → Nat → Prop
  | reject {r} : ¬R.ok r → Trace R cheap r r 0
  | pass {r} : R.ok r → (∀ x ∈ cheap, R.safe r x) → Trace R cheap r r 1
  | push {r x z t} : R.ok r → x ∈ cheap → ¬R.safe r x →
      Trace R cheap (x::r) z t → Trace R cheap r z (t+1)

open Classical in
theorem traceBound {R : Rule α} {cheap r z : List α} {t : Nat}
    (h : Trace R cheap r z t) (sub : r ⊆ cheap) :
    z ⊆ cheap ∧ (R.ok z ↔ R.ok cheap) ∧ z.length ≤ r.length + t ∧
      t ≤ (if _ : R.ok r then R.left r + 1 else 0) := by
  classical
  induction h with
  | reject bad =>
    exact ⟨sub, ⟨fun good => (bad good).elim, R.down _ _ sub⟩, by simp, by simp⟩
  | pass good safe =>
    exact ⟨sub, ⟨fun _ => R.sound _ _ good safe, R.down _ _ sub⟩, by omega, by simp [good]⟩
  | @push r x z t good mem out _ ih =>
    obtain ⟨s,e,l,b⟩ := ih (by simpa using And.intro mem sub)
    refine ⟨s,e,by simp at l; omega,?_⟩
    simp only [dite_eq_left good]
    split at b
    · rename_i ok
      have := R.progress _ _ good out ok
      omega
    · omega

/-- Rank above a fixed contracted flat. The only assumptions are
monotonicity and that dependence persists on supersets. -/
def rankRule (rank : List α → Nat) (x : α) (d : Nat)
    (mono : ∀ a b, a ⊆ b → rank a ≤ rank b)
    (dep : ∀ a b y, a ⊆ b → rank (y::a) = rank a → rank (y::b) = rank b) :
    Rule α where
  ok r := rank r ≤ d ∧ rank r < rank (x::r)
  down a b sub hb := by
    have := mono a b sub
    have lo := mono a (x::a) (by simp)
    by_cases h : rank (x::a) = rank a
    · have := dep a b x sub h
      omega
    · omega
  safe r y := rank (y::r) = rank r
  sound r s hr safe := by
    have lift (t : List α) (h : t ⊆ s) : rank (t ++ r) = rank r := by
      induction t with
      | nil => rfl
      | cons y t ih =>
        rw [List.cons_append, dep r (t ++ r) y (by simp)
          (safe y (h (by simp)))]
        exact ih (fun _ m => h (List.mem_cons_of_mem _ m))
    have eq := lift s (by simp)
    have hi := mono s (s ++ r) (by simp)
    have lo := mono s (x::s) (by simp)
    have hx := mono (x::r) (x::(s ++ r)) (by simp)
    by_cases h : rank (x::s) = rank s
    · have := dep s (s ++ r) x (by simp) h
      omega
    · omega
  left r := d - rank r
  progress r y _ fresh good := by
    have := mono r (y::r) (by simp)
    omega

end LinearMatroid.RankPilot
