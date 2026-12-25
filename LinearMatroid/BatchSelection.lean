import Std

/-! Overlapping unordered selection. All rank numbers below are for
analysis only. Sampling is over occurrences, including repeated keys. -/
namespace LinearMatroid.BatchSelection
open Classical
noncomputable section

/-- Sum of inspected prefix lengths over all assignments of the next
L occurrences to 2k buckets, given b buckets already occupied. -/
def volume (k : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | L+1, b =>
    if b < k then (2*k)^(L+1) + b * volume k L b +
      (2*k-b) * volume k L (b+1)
    else 0

theorem occupancy (k L b : Nat) :
    volume k L b ≤ (2*k)^L * (2*(k-b)) := by
  induction L generalizing b with
  | zero => simp [volume]
  | succ L ih =>
    rw [volume]
    split
    · next h =>
      have e : 2*(k-b) = 2*(k-(b+1)) + 2 := by omega
      have a := Nat.mul_le_mul_left b (ih b)
      have c := Nat.mul_le_mul_left (2*k-b) (ih (b+1))
      have ub : 2*k-b + b = 2*k := by omega
      have pos := Nat.mul_le_mul_left ((2*k)^L) (show 2*k ≤ 2*(2*k-b) by omega)
      rw [Nat.pow_succ,e] at *
      generalize (2*k)^L = p at *
      have id : p*(2*k)*(2*(k-(b+1))+2) =
          b*(p*(2*(k-(b+1))+2)) + (2*k-b)*(p*(2*(k-(b+1)))) +
          p*(2*(2*k-b)) := by
        conv => lhs; rw [← ub]
        grind
      omega
    · exact Nat.zero_le _

/-- A proposed orientation is uniquely determined by the histogram
of winners on the queried edges. Fix the true order and use its ranks
as prices. Equality of the histograms implies equality of the sums. -/
theorem orient {α : Type} (edges : List α) (actual guess : α → Nat)
    (best : ∀ e ∈ edges, actual e ≤ guess e)
    (same : (edges.map actual).Perm (edges.map guess)) :
    ∀ e ∈ edges, actual e = guess e := by
  have inv {s t : List Nat} (p : s.Perm t) : s.sum = t.sum := by
    induction p with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp; omega
    | trans _ _ a b => exact a.trans b
  have h := inv same
  suffices ∀ l : List α, l ⊆ edges →
      (l.map actual).sum ≤ (l.map guess).sum ∧
      ((l.map actual).sum = (l.map guess).sum → ∀ e ∈ l, actual e = guess e)
      from (this edges (fun _ h => h)).2 h
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    intro sub
    obtain ⟨h₁,h₂⟩ := ih (fun _ p => sub (.tail _ p))
    have := best a (sub (.head _))
    simp only [List.map_cons,List.sum_cons,List.mem_cons]
    refine ⟨by omega,fun eq e mem => ?_⟩
    rcases mem with rfl|mem
    · omega
    · exact h₂ (by omega) e mem

/-- For a set of m distinct bit strings, at most m−1 coordinates
are needed to tell every two apart. -/
theorem distinguish {α ι : Type} (v : α → ι → Bool)
    (sep : ∀ x y, x ≠ y → ∃ i, v x i ≠ v y i)
    (xs : List α) :
    ∃ js : List ι, js.length ≤ xs.length - 1 ∧
      ∀ x ∈ xs, ∀ y ∈ xs, (∀ i ∈ js, v x i = v y i) → x = y := by
  induction xs with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons a xs ih =>
    obtain ⟨js,size,dist⟩ := ih
    by_cases h : ∃ b ∈ xs, a ≠ b ∧ ∀ i ∈ js, v a i = v b i
    · obtain ⟨b,mem,ne,ab⟩ := h
      obtain ⟨i,diff⟩ := sep a b ne
      have pos : 0 < xs.length := List.length_pos_of_mem mem
      refine ⟨i::js,by simp; omega,?_⟩
      have one (z : α) (mz : z ∈ xs) (az : ∀ j ∈ i::js, v a j = v z j) : False := by
        have e := dist z mz b mem (fun j m =>
          (az j (.tail _ m)).symm.trans (ab j m))
        exact diff (e ▸ az i (.head _))
      intro x mx y my eq
      rcases List.mem_cons.mp mx with rfl|mxs <;> rcases List.mem_cons.mp my with rfl|mys
      · rfl
      · exact (one _ mys eq).elim
      · exact (one _ mxs (fun j m => (eq j m).symm)).elim
      · exact dist _ mxs _ mys (fun j m => eq j (.tail _ m))
    · refine ⟨js,by simp; omega,?_⟩
      simp only [List.mem_cons]
      grind
end
end LinearMatroid.BatchSelection
