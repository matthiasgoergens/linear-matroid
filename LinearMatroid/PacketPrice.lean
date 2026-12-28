import Std

/-! Posterior interval rounding. Represent a rational fractional cover by
repeating intervals with multiplicity, after clearing denominators. -/
namespace LinearMatroid.PacketPrice

abbrev Arc := Nat × Nat

def covers (e : Arc) (i : Nat) : Nat :=
  if e.1 ≤ i ∧ i < e.2 then 1 else 0

def mass (es : List Arc) (i : Nat) := (es.map (fun e => covers e i)).sum

def pay (c : Nat → Nat → Nat) (es : List Arc) :=
  (es.map (fun e => c e.1 e.2)).sum

def path : Nat → List Arc → Prop
  | j, [] => j = 0
  | j, e::es => e.2 = j ∧ e.1 < j ∧ path e.1 es

/-- Extend the shortest-path labels by one position. -/
theorem shortest (c : Nat → Nat → Nat)
    (trim : ∀ i j, i < j → c i j ≤ c i (j+1)) (n : Nat) :
    ∃ d : Nat → Nat, d 0 = 0 ∧ (∀ ⦃i j⦄, i ≤ j → d i ≤ d j) ∧
      (∀ i j, i < j → j ≤ n → d j ≤ d i + c i j) ∧
      (∀ j ≤ n, ∃ es, path j es ∧ pay c es = d j) := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0,rfl,fun _ _ _ => Nat.le_refl _,by intros; omega,?_⟩
    intro j h
    exact ⟨[],by simp [path]; omega,rfl⟩
  | succ n ih =>
    obtain ⟨d,h0,mono,edge,reach⟩ := ih
    let f := fun i => d i + c i (n+1)
    have best (k : Nat) : ∃ i ≤ k, ∀ j ≤ k, f i ≤ f j := by
      induction k with
      | zero => exact ⟨0,by omega,by intro j h; simp [show j = 0 by omega]⟩
      | succ k ih =>
        obtain ⟨i,hi,m⟩ := ih
        by_cases h : f i ≤ f (k+1)
        · exact ⟨i,by omega,fun j hj => by
            rcases Nat.eq_or_lt_of_le hj with e|e
            · exact e.symm ▸ h
            · exact m j (by omega)⟩
        · exact ⟨k+1,by omega,fun j hj => by
            rcases Nat.eq_or_lt_of_le hj with e|e
            · rw [e]; omega
            · exact Nat.le_trans (by omega : f (k+1) ≤ f i) (m j (by omega))⟩
    obtain ⟨a,ha,b⟩ := best n
    have inc : d n ≤ f a := by
      unfold f
      rcases Nat.eq_or_lt_of_le ha with h|h
      · rw [h]; omega
      · have := edge a n h (by omega)
        have := trim a n h
        omega
    refine ⟨fun j => if j ≤ n then d j else f a,by simp [h0],?_,?_,?_⟩
    · intro i j ij
      have := mono ij
      simp only
      split <;> split <;> first | omega | exact Nat.le_trans (mono (by omega)) inc
    · intro i j ij hj
      simp only [ite_eq_left (show i ≤ n by omega)]
      split
      · exact edge i j ij (by omega)
      · rw [show j = n+1 by omega]
        exact b i (by omega)
    · intro j hj
      simp only
      split
      · exact reach j (by omega)
      · obtain ⟨es,h,p⟩ := reach a ha
        refine ⟨(a,n+1)::es,⟨by simp; omega,by simp; omega,h⟩,?_⟩
        simp [pay] at p ⊢
        unfold f
        omega

def value (d : Nat → Nat) (j : Nat) (es : List Arc) :=
  (es.map (fun e => d (min j e.2) - d (min j e.1))).sum

theorem tick (d : Nat → Nat) (mono : ∀ ⦃i j⦄, i ≤ j → d i ≤ d j)
    (j : Nat) (es : List Arc) :
    value d (j+1) es = value d j es + mass es j * (d (j+1) - d j) := by
  induction es with
  | nil => simp [value,mass]
  | cons e es ih =>
    have h : d (min (j+1) e.2) - d (min (j+1) e.1) =
        d (min j e.2) - d (min j e.1) + covers e j * (d (j+1) - d j) := by
      have inc : d j ≤ d (j+1) := mono (Nat.le_succ j)
      unfold covers
      by_cases l : e.1 ≤ j <;> by_cases r : e.2 ≤ j
      · simp [Nat.min_eq_right l,Nat.min_eq_right r,
          Nat.min_eq_right (show e.1 ≤ j+1 by omega),
          Nat.min_eq_right (show e.2 ≤ j+1 by omega),show ¬j < e.2 by omega]
      · have := mono l
        simp [l, Nat.min_eq_right (show e.1 ≤ j+1 by omega),
          Nat.min_eq_left (show j+1 ≤ e.2 by omega),Nat.min_eq_left (show j ≤ e.2 by omega),
          show j < e.2 by omega]
        omega
      · have := mono r
        simp [r, l, Nat.min_eq_right (show e.2 ≤ j+1 by omega),
          Nat.min_eq_left (show j+1 ≤ e.1 by omega),Nat.min_eq_left (show j ≤ e.1 by omega)]
        omega
      · simp [l,Nat.min_eq_left (show j+1 ≤ e.1 by omega),
          Nat.min_eq_left (show j ≤ e.1 by omega),Nat.min_eq_left (show j+1 ≤ e.2 by omega),
          Nat.min_eq_left (show j ≤ e.2 by omega)]
    simp only [mass,value,List.map_cons,List.sum_cons,Nat.add_mul] at ih ⊢
    omega

theorem round (c : Nat → Nat → Nat)
    (trim : ∀ i j, i < j → c i j ≤ c i (j+1)) (n k : Nat) (es : List Arc)
    (valid : ∀ e ∈ es, e.1 < e.2 ∧ e.2 ≤ n)
    (cover : ∀ j < n, k ≤ mass es j) :
    ∃ p, path n p ∧ k * pay c p ≤ pay c es := by
  obtain ⟨d,z,mono,edge,reach⟩ := shortest c trim n
  obtain ⟨p,h,v⟩ := reach n (by omega)
  refine ⟨p,h,?_⟩
  rw [v]
  have lower (j : Nat) (hj : j ≤ n) : k * d j ≤ value d j es := by
    induction j with
    | zero => simp [z]
    | succ j ih =>
      rw [tick d mono]
      have a := Nat.mul_le_mul_right (d (j+1) - d j) (cover j (by omega))
      have b := ih (by omega)
      rw [Nat.mul_sub] at a
      omega
  apply Nat.le_trans (lower n (by omega))
  clear lower cover
  induction es with
  | nil => simp [value,pay]
  | cons e es ih =>
    obtain ⟨a,b⟩ := valid e (by simp)
    have := edge _ _ a b
    have u := ih (fun y hy => valid y (by simp [hy]))
    simp only [value,pay,List.map_cons,List.sum_cons,Nat.min_eq_right b,
      Nat.min_eq_right (show e.1 ≤ n by omega)] at u ⊢
    omega

end LinearMatroid.PacketPrice
