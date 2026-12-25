import LinearMatroid.Deadline

namespace LinearMatroid.WitnessClock
open Classical
variable {α : Type}

/-- Every retained winner adjacent to a marked outsider lies no
later than that outsider. More than k retained neighbours tie it. -/
structure Token (date : α → Nat) where
  adj : List α
  own : Nat
  k : Nat
  forward : ∀ x ∈ adj, date x ≤ own
  witness : k < sizeOfMask (fun x => date x = own) adj

variable {date : α → Nat}

def Token.enabled (z : Token date) (known : Mask α) : Prop :=
  sizeOfMask (fun x => ¬known x) z.adj ≤ z.k

theorem countMono {A B : Mask α} (sub : Sub A B) (xs : List α) :
    sizeOfMask A xs ≤ sizeOfMask B xs := by
  by_cases h : ∃ x ∈ xs, B x ∧ ¬A x
  · exact Nat.le_of_lt (UnseenFlood.drops B A xs sub h)
  induction xs with
  | nil => simp [sizeOfMask,tally]
  | cons x xs ih =>
    have h' : B x → A x := by grind
    have e : A x = B x := propext ⟨sub x,h'⟩
    specialize ih (by grind)
    simp only [sizeOfMask,tally] at *
    simp only [e]
    omega

theorem Token.sound (z : Token date) {u : Nat} {known : Mask α}
    (valid : ∀ x, known x → date x < u) (on : z.enabled known) :
    z.own < u := by
  apply Classical.byContradiction
  intro bad
  have sub : Sub (fun x => date x = z.own) (fun x => ¬known x) := by
    intro x hx hk
    exact bad (hx ▸ valid x hk)
  exact Nat.not_lt_of_ge (Nat.le_trans (countMono sub z.adj) on) z.witness

def Token.rule (z : Token date) : Deadline.Rule α where
  enabled := z.enabled
  targets x := x ∈ z.adj
  mono := by
    intro A B sub on
    have h : Sub (fun x => ¬B x) (fun x => ¬A x) := fun x hn ha => hn (sub x ha)
    exact Nat.le_trans (countMono h z.adj) on

theorem propagation {u : Nat} {seed reached : Mask α}
    (init : ∀ x, seed x → date x < u)
    (run : Deadline.Reach (fun r => ∃ z : Token date, r = z.rule) seed reached) :
    ∀ x, reached x → date x < u := by
  apply Deadline.safe (block := fun x => date x < u) init _ run
  rintro _ ⟨z,rfl⟩ A h on x hx
  exact Nat.lt_of_le_of_lt (z.forward x hx) (z.sound h on)

/-- A previous residual's retirement threshold can equal the
current one. A trigger used as a seed needs strict inequality. -/
theorem seedBound (x own observed u : Nat) (edge : x ≤ own)
    (report : own < u ∨ (own < observed ∧ observed ≤ u)) : x < u := by omega

theorem pretest (z : Token date) {u slot : Nat} {known : Mask α}
    (valid : ∀ x, known x → date x < u) (on : z.enabled known)
    (inside : slot < z.own) : slot < u-1 := by
  have := z.sound valid on
  omega

/-- P predictions, D residuals, W retained winners, M marked outsiders.
All expectations scaled to common integer units. -/
theorem obstruction (n P D W M J R T : Nat)
    (force : 2^20*P ≤ 8*n + J + W + 3*M)
    (weighted : 2^32*R ≤ 8*n + J + 2*D)
    (patch : J ≤ 2*(R+T)) (tiny : 2^24*T ≤ n)
    (fail : n < 2^16*(R+T)) (many : D ≤ 2*P) :
    2^14*n < D ∧ 500000*D < W + 3*M := by omega

end LinearMatroid.WitnessClock

namespace LinearMatroid.WitnessClock

/-- If there are at most K winner occurrences per target path, the
scaled causal inequality absorbs the cost of the paths for every K. -/
theorem shortPaths (n D W M K J R T : Nat)
    (force : (2^20 + 4*K)*D ≤ 8*n + J + W + 3*M)
    (paths : W ≤ K*D) (marks : M ≤ D + W)
    (weighted : 2^32*R ≤ 8*n + J + 2*D)
    (patch : J ≤ 2*(R+T)) (tiny : 2^24*T ≤ n) :
    2^16*(R+T) ≤ n := by
  rw [Nat.add_mul, Nat.mul_assoc] at force
  omega

/-- A shortest path from outsider to outsider alternates. Trimming
both endpoints in the dual loses at most one spoke. -/
theorem trim (k winners : Nat) (_pos : 1 ≤ k)
    (noFan : winners - 1 < k) : winners ≤ k ∧ 2*winners ≤ 2*k := by omega

end LinearMatroid.WitnessClock
