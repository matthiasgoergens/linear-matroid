import Std

/-! Accounting for a cover of the exchange graph between the outer
chains of ABC and CBA. All tracks are indexed by middle prefix size. -/
namespace LinearMatroid.ExchangeGrid

def total (fs : List (Nat → Nat)) (t : Nat) := (fs.map (fun f => f t)).sum

def rises (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | t+1 => rises f t + (f (t+1) - f t)

def falls (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => falls f t + (f t - f (t+1))

/-- One interval of ones, possibly empty. -/
def interval (f : Nat → Nat) : Prop :=
  (∀ i, f i ≤ 1) ∧ ∀ i j k, i ≤ j → j ≤ k → f i = 1 → f k = 1 → f j = 1

theorem once (f : Nat → Nat) (h : interval f) (t : Nat) :
    rises f t ≤ 1 ∧ falls f t ≤ 1 ∧ rises f t = falls f t + f t ∧
    (0 < rises f t → ∃ i ≤ t, f i = 1) := by
  induction t with
  | zero =>
    simp only [rises,falls]
    have := h.1 0
    exact ⟨this,by omega,by omega,fun _ => ⟨0,by omega,by omega⟩⟩
  | succ t ih =>
    rw [rises,falls]
    have u := h.1 (t+1)
    have v := h.1 t
    have r : 0 < rises f t → f (t+1) = 1 → f t = 1 := by
      intro a b
      obtain ⟨i,l,e⟩ := ih.2.2.2 a
      exact h.2 i t (t+1) l (by omega) e b
    refine ⟨by omega,by omega,by omega,?_⟩
    intro p
    by_cases z : 0 < rises f t
    · obtain ⟨i,l,e⟩ := ih.2.2.2 z
      exact ⟨i,by omega,e⟩
    · exact ⟨t+1,by omega,by omega⟩

private theorem addTrack (f g : Nat → Nat) (t : Nat) :
    rises (fun i => f i + g i) t ≤ rises f t + rises g t ∧
    falls (fun i => f i + g i) t ≤ falls f t + falls g t := by
  induction t with
  | zero => simp [rises,falls]
  | succ t ih => simp only [rises,falls]; omega

theorem tracks (fs : List (Nat → Nat)) (h : ∀ f ∈ fs, interval f) (t : Nat) :
    rises (total fs) t ≤ fs.length ∧ falls (total fs) t ≤ fs.length := by
  induction fs with
  | nil =>
    induction t with
    | zero => simp [rises,falls,total]
    | succ t ih => simp only [rises,falls]; simpa [total] using ih
  | cons f fs ih =>
    have a := once f (h f (by simp)) t
    have b := ih (fun g hg => h g (by simp [hg]))
    have c := addTrack f (total fs) t
    change rises (fun i => f i + total fs i) t ≤ fs.length + 1 ∧
      falls (fun i => f i + total fs i) t ≤ fs.length + 1
    omega

/-- Rank increments of a middle label at four corners. A rise in
cumulative blocked rows forces an equal rise in the dot count. -/
theorem corner (u v d e empty side full : Nat)
    (mono : full ≤ side ∧ side ≤ empty ∧ empty ≤ 1)
    (rows : v + full = u + side)
    (dots : e + empty + full = d + 2*side) : v ≤ u + (e-d) := by
  omega

/-- One track per cover vertex and one per pair of opposite cover
vertices. The latter pay only when a doubly counted dot disappears. -/
theorem bound (hubs pairs : List (Nat → Nat))
    (hh : ∀ f ∈ hubs, interval f) (hp : ∀ f ∈ pairs, interval f)
    (blocked dots : Nat → Nat) (m : Nat)
    (cover : ∀ i, dots i + total pairs i = total hubs i)
    (start : blocked 0 = dots 0)
    (step : ∀ i, i < m → blocked (i+1) ≤ blocked i + (dots (i+1) - dots i)) :
    blocked m ≤ hubs.length + pairs.length := by
  have aux (t : Nat) (ht : t ≤ m) :
      blocked t ≤ rises (total hubs) t + falls (total pairs) t := by
    induction t with
    | zero =>
      rw [rises,falls]
      have := cover 0
      omega
    | succ t ih =>
      rw [rises,falls]
      have := ih (by omega)
      have := cover t
      have := cover (t+1)
      have := step t ht
      omega
  have := aux m (by omega)
  have := tracks hubs hh m
  have := tracks pairs hp m
  omega

end LinearMatroid.ExchangeGrid
