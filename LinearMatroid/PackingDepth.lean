import LinearMatroid.Seal

namespace LinearMatroid.PackingDepth

variable {α : Type} [DecidableEq α]

def volume (w : α → Nat) (xs : List α) := (xs.map w).sum

/-- Each branch selects one available minimum. Stop at a prescribed
depth, so the bound also holds for partial order transcripts. -/
def count (choices : List α → List α) : Nat → List α → Nat
  | 0, _ => 1
  | t+1, xs => ((choices xs).map (fun x => count choices t (xs.erase x))).sum

theorem remove (w : α → Nat) (xs : List α) (x : α) (hx : x ∈ xs) :
    volume w (xs.erase x) + w x = volume w xs := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    by_cases e : a = x
    · subst a; simp [volume,Nat.add_comm]
    · have h := ih ((List.mem_cons.mp hx).resolve_left (Ne.symm e))
      simp [e,volume] at h ⊢
      omega

omit [DecidableEq α] in
private theorem sumLe (xs : List α) (f g : α → Nat) (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,hb⟩ := List.forall_mem_cons.mp h
    exact Nat.add_le_add ha (ih hb)

/-- Kraft's inequality on each currently available antichain, scaled
by 2 to the remaining volume, pays for the whole order. -/
theorem orders (w : α → Nat) (choices : List α → List α)
    (sub : ∀ xs, choices xs ⊆ xs)
    (cap : ∀ xs, ((choices xs).map (fun x => 2^(volume w xs - w x))).sum ≤
      2^(volume w xs)) (t : Nat) (xs : List α) :
    count choices t xs ≤ 2^(volume w xs) := by
  induction t generalizing xs with
  | zero => simp [count, Nat.one_le_pow]
  | succ t ih =>
    rw [count]
    apply Nat.le_trans _ (cap xs)
    apply sumLe
    intro x hx
    have hv := remove w xs x (sub xs hx)
    rw [show volume w xs - w x = volume w (xs.erase x) by omega]
    exact ih _

omit [DecidableEq α] in
theorem growth (w : α → Nat) (xs : List α) (a : Nat)
    (bound : ∀ x ∈ xs, a ≤ w x)
    (many : 2^(volume w xs) <
      (xs.map (fun x => 2^(volume w xs - w x))).sum) :
    a * (2^a + 1) ≤ volume w xs := by
  have low : a * xs.length ≤ volume w xs := by
    clear many
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨ha,hb⟩ := List.forall_mem_cons.mp bound
      simpa [volume,Nat.mul_add,Nat.add_comm] using Nat.add_le_add ha (ih hb)
  have high : (xs.map (fun x => 2^(volume w xs - w x))).sum ≤
      xs.length * 2^(volume w xs - a) := by
    have h := sumLe xs (fun x => 2^(volume w xs - w x))
      (fun _ => 2^(volume w xs - a)) (fun x hx =>
        Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (bound x hx) _))
    have const (ys : List α) (c : Nat) : (ys.map (fun _ => c)).sum = ys.length * c := by
      induction ys <;> simp [Nat.add_mul,Nat.add_comm, *]
    rw [const] at h
    exact h
  have pos : 0 < xs.length := by
    cases xs <;> simp_all
  have le := Nat.le_trans (Nat.le_of_eq (Nat.mul_one a).symm)
    (Nat.mul_le_mul_left a pos)
  have aux : 2^a < xs.length := by
    have h := Nat.lt_of_lt_of_le many high
    rw [show 2^(volume w xs) = 2^a * 2^(volume w xs - a) from
      by rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_trans le low)]] at h
    exact Nat.lt_of_mul_lt_mul_right h
  exact Nat.le_trans (Nat.mul_le_mul_left a aux) low


/-- Per-level denominator 2048 * 2^j. This pays for one trigger
per large block and one mistake per removed label. -/
theorem budget (n H z edits triggers misses : Nat)
    (pos : 0 < H)
    (cover : (32768 * H) * z ≤ 21 * (n * H))
    (cut : 2048 * edits ≤ 2 * n)
    (del : 2048 * triggers ≤ 2 * n)
    (total : misses ≤ z + edits + triggers) : 96 * misses ≤ n := by
  exact Seal.errorBudget n H z (edits+triggers) misses pos
    (Nat.le_trans cover (Nat.mul_le_mul_right _ (by decide))) (by omega) (by omega)


/-- A cut in a truncated direct sum. Each side has pre-truncation
rank a or b. If the discarded rank exceeds K, some side is small. -/
theorem smallSide (a b cap K : Nat) (deficit : cap + K < a+b)
    (low : min a cap + min b cap ≤ cap + K) :
    min a cap ≤ K ∨ min b cap ≤ K := by omega

/-- The last step of the first prefix whose rank exceeds K picks
a block with complement of rank at most K. -/
theorem giant (before after tail rest cap K : Nat)
    (small : before ≤ K) (above : K < after)
    (cut : after ≤ K ∨ tail ≤ K)
    (subadd : rest ≤ before + tail)
    (other : rest ≤ K ∨ cap ≤ rest + K)
    (big : 3*K < cap) : rest ≤ K := by omega

/-- Use units of 1/(2048·2^j). At most eight units of initial
damage, then one for the new cut. A bad child costs sixteen. -/
theorem survivors (bad children : Nat) (s : Nat) (pos : 0 < s)
    (loss : 16 * bad * s ≤ 9 * (children * s)) :
    4 * bad ≤ 3 * children := by
  rw [← Nat.mul_assoc] at loss
  have := Nat.le_of_mul_le_mul_right loss pos
  omega

end LinearMatroid.PackingDepth
