import LinearMatroid.SharedPrices
import LinearMatroid.Seal

namespace LinearMatroid.DenseSeal

/-- The extra factor 1024 pays for predicting the nominees directly. -/
theorem growth (h w : Nat → Nat) (d z : Nat)
    (step : ∀ j, j < d → h (j+1) ≤ h j + w j)
    (score : ∀ j, j ≤ d → w j ≤ 1024*h j + z) :
    w d ≤ 2048^d * (1024*h 0 + z) := by
  have bound (i : Nat) (le : i ≤ d) : 1024*h i + z ≤ 2048^i * (1024*h 0 + z) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := step i le
      have := score i (by omega)
      specialize ih (by omega)
      rw [Nat.pow_succ,Nat.mul_comm (2048^i),Nat.mul_assoc]
      omega
  exact Nat.le_trans (score d (by omega)) (bound d (by omega))

theorem profit (m d B z initial final : Nat)
    (many : m ≤ 2*d*final)
    (small : 8192*d*B*initial ≤ m)
    (bound : final ≤ B*(1024*initial+z)) : m ≤ 4*d*B*z := by
  have h := Nat.mul_le_mul_left (2*d) bound
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm B 1024,
    Nat.mul_left_comm d 1024] at *
  omega

/-- Among the closed neighbourhood in a random ordering, the first
sampled label has disjoint possible identities. Count equally likely
outcomes, allowing a common denominator for biased coins. -/
theorem firstHit (neighbours : List Nat) (count : Nat → Nat)
    (ways total d : Nat) (same : ∀ i ∈ neighbours, count i = ways)
    (degree : d+1 ≤ neighbours.length)
    (unique : (neighbours.map count).sum ≤ total) :
    (d+1)*ways ≤ total := by
  have eq : (neighbours.map count).sum = neighbours.length * ways := by
    clear unique degree
    induction neighbours with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      rw [same i (by simp),ih (fun j h => same j (by simp [h])),Nat.add_comm]
  rw [eq] at unique
  exact Nat.le_trans (Nat.mul_le_mul_right ways degree) unique

/-- Every vertex outside the decoded connected set recovers its
block via the earliest adjacent outsider there. Terminal winners
have no such outsider. -/
theorem recover {α : Type} (edge : α → α → Prop) (block : α → Nat)
    (selected : α → Prop) (terminal : Nat)
    (forward : ∀ x y, edge x y → block x ≤ block y)
    (closed : ∀ y, selected y → block y < terminal)
    (x : α) (cap : block x ≤ terminal)
    (hit : block x < terminal → ∃ y, edge x y ∧ selected y ∧ block y = block x)
    (i : Nat) (either : i = terminal ∨ ∃ y, edge x y ∧ selected y ∧ block y = i)
    (least : ∀ y, edge x y → selected y → i ≤ block y) : i = block x := by
  have lo : block x ≤ i := by
    rcases either with h | ⟨y,e,_,h⟩
    · omega
    · exact h ▸ forward x y e
  by_cases a : block x < terminal
  · obtain ⟨y,e,s,h⟩ := hit a
    have := least y e s
    omega
  rcases either with h | ⟨y,_,s,h⟩
  · omega
  · have := closed y s
    omega

/-- Cost of connecting a dominating set, given the initial count of
sample components and uncovered vertices. -/
theorem extras (uncovered parts added links : Nat)
    (cover : added ≤ uncovered) (connect : links ≤ 2*(parts+added)) :
    added + links ≤ 3*uncovered + 2*parts := by omega

/-- Successful reductions charge their whole volume to disjoint
removed labels. -/
theorem volume (m w M W rate : Nat)
    (here : m ≤ rate*w) (rest : M ≤ rate*W) :
    m+M ≤ rate*(w+W) := by rw [Nat.mul_add]; omega

/-- Common integer scaling also covers expectations. -/
theorem finalBudget (n extra base b misses : Nat) (pos : 0 < b)
    (loss : b*misses ≤ 2*base + 2*b*extra)
    (reserve : 1024*extra ≤ 2*n) (bits : 1024*base ≤ b*n) :
    96*misses ≤ n := by
  rw [Nat.mul_assoc 2 b extra] at loss
  have h := Nat.mul_le_mul_left b reserve
  rw [Nat.mul_left_comm b 1024,Nat.mul_left_comm b 2] at h
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm b 96]
  omega

end LinearMatroid.DenseSeal
