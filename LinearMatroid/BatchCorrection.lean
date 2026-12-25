import LinearMatroid.BatchBases
import LinearMatroid.ExchangeBoundary

namespace LinearMatroid.BatchCorrection
open Classical LocalOrder BatchBases
noncomputable section
variable {α : Type}

/-- Full fair coin tree. Indices are depth, maximum winning heads on
any path, and totals of light count and its square. Forced insertions
may occur between coin tosses without using a head. -/
inductive Trial : Nat → Nat → Nat → Nat → Prop where
  | done : Trial 0 0 0 0
  | skip {d a b x y u v} : Trial d a x y → Trial d b u v →
      Trial (d+1) (max a b) (x+u) (y+v)
  | light {d a b x y u v} : Trial d a x y → Trial d b u v →
      Trial (d+1) (max (a+1) b) (2^(d+1)+x+u) (2^(d+1)+2*(x+u)+y+v)

theorem valid {d a x y k} (t : Trial d a x y) (h : a ≤ k) : Scan d k x y := by
  induction t generalizing k with
  | done => exact .done _
  | skip _ _ l r => exact .skip (l (by omega)) (r (by omega))
  | light _ _ l r =>
    cases k with
    | zero => omega
    | succ k => exact .light (l (by omega)) (r (by omega))

theorem lightMoments {d a x y k} (t : Trial d a x y) (h : a ≤ k) :
    x ≤ 2^d*(2*k) ∧ y ≤ 2^d*(4*k*k+2*k) := moments (valid t h)

/-- External winners after adding internal challengers were already
winners in the cross-only problem with the same contracted rows. -/
theorem poolWinner (M : Rank α) (C A V : Mask α) (sub : Sub A V)
    (x : α) (hx : A x) (t : List α) (w : pick M C V x t) :
    pick M C A x t := by
  refine ⟨hx, Rank.smaller ?_ w.2⟩
  intro y h
  rcases h with h | ⟨a,b⟩
  · exact Or.inl h
  exact Or.inr ⟨a,sub y b⟩

theorem square (k u v m : Nat) (h : m ≤ 2*k+u+v) :
    m*m ≤ 16*(k*k+u*u+v*v) := by
  have aux (a : Nat) (b : m ≤ 4*a) : m*m ≤ 16*(a*a) := by
    have := Nat.mul_le_mul b b
    grind
  by_cases a : k ≤ u
  · by_cases b : u ≤ v
    · have := aux v (by omega)
      omega
    have := aux u (by omega)
    omega
  by_cases b : k ≤ v
  · have := aux v (by omega)
    omega
  have := aux k (by omega)
  omega

/-- Leaves, sum of squared loads, root load, total local comparisons.
Three solves are allowed at each node. -/
inductive Bill : Nat → Nat → Nat → Nat → Prop where
  | leaf {s m c} : m ≤ 1+s → c ≤ 3*(m*m) → Bill 1 (s*s) s c
  | join {n q x a l r y b s m c} : Bill n q x a → Bill l r y b →
      m ≤ x+y+s → c ≤ 3*(m*m) → Bill (n+l) (q+r+s*s) s (a+b+c)

theorem bill {n q s c} (h : Bill n q s c) :
    c + 48*(s*s) ≤ 96*(n+q) := by
  induction h with
  | @leaf s m c hm hc =>
    have := square 1 s 0 m (by omega)
    omega
  | @join n q x a l r y b s m c _ _ hm hc left right =>
    have := square s x y m (by omega)
    omega

end
end LinearMatroid.BatchCorrection
