import LinearMatroid.VolumeForecast

/-! Biased masks. Integer weights give exact identities without real logs. -/
namespace LinearMatroid.BiasedForecast
open VolumeForecast

/-- Change the mean from p/d to v/d with v ≤ p. A mixture of rates
q/d is represented by a list of numerators. The new denominator is d*p. -/
theorem thin (qs : List Nat) (p v : Nat) (mean : qs.sum = qs.length * p) :
    (qs.map (fun q => q*v)).sum = qs.length * (p*v) := by
  rw [← Nat.mul_assoc,← mean]
  clear mean
  induction qs with
  | nil => simp
  | cons q qs ih => simp [ih,Nat.add_mul]

theorem displacement (q v p d c : Nat) (_h : v ≤ p) (hq : q ≤ d)
    (lo : d ≤ c*p) :
    q*p - q*v ≤ c*p*(p-v) := by
  rw [← Nat.mul_sub]
  exact Nat.mul_le_mul_right _ (Nat.le_trans hq lo)

/-- Weights of the two outcomes can vary at every position. -/
def count : List (Nat × Nat) → (List Bool → Nat) → Nat
  | [], f => f []
  | (u,v)::qs, f =>
    u * count qs (fun bs => f (true::bs)) + v * count qs (fun bs => f (false::bs))

def budget (d m : Nat) : List (Option Bool) → Nat
  | [] => 1
  | p::ps => (if p.isSome then 2*d-m else 2*d) * budget d m ps

/-- Each miss costs a factor at most (2d-m)/(2d) when both outcomes
have weight at least m. The leaf scaling is 2 per coordinate. -/
theorem weighted (d m : Nat) (ps : List (Option Bool)) (qs : List (Nat × Nat))
    (len : qs.length = ps.length) (bounds : ∀ q ∈ qs, q.1 + q.2 = d ∧ m ≤ q.1 ∧ m ≤ q.2)
    (f : List Bool → Nat) (a : Nat)
    (h : ∀ bs, bs.length = ps.length → f bs ≤ a * cap ps bs) :
    count qs f ≤ a * budget d m ps := by
  induction ps generalizing qs f a with
  | nil =>
    cases qs with
    | nil => simpa [count,budget,cap] using h [] rfl
    | cons => simp at len
  | cons p ps ih =>
    obtain _|⟨⟨u,v⟩,qs⟩ := qs
    · simp at len
    have child (b : Bool) := ih qs (by simpa using len)
      (fun q hq => bounds q (List.mem_cons_of_mem _ hq))
      (fun bs => f (b::bs)) (a * factor p b)
      (fun bs e => by simpa [cap,Nat.mul_assoc] using h (b::bs) (by simp [e]))
    have b := bounds (u,v) (by simp)
    have step : u * factor p true + v * factor p false ≤
        (if p.isSome then 2*d-m else 2*d) := by
      cases p with
      | none => simp [factor] at *; omega
      | some x => cases x <;> simp [factor] at * <;> omega
    rw [count,budget]
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left u (child true))
      (Nat.mul_le_mul_left v (child false)))
    apply Nat.le_trans _ (Nat.mul_le_mul_left a (Nat.mul_le_mul_right (budget d m ps) step))
    exact Nat.le_of_eq (by grind)

end LinearMatroid.BiasedForecast
