import LinearMatroid.PilotFreedom

/-! A common contraction can make many individually free copy classes
compete for the same rank. See PILOT_PADDING.md. -/
namespace LinearMatroid.ProbePadding
open SplitWidth PilotFreedom
variable {α β : Type} (R : Capacity α)

/-- p counts an independent set inside first replicas. K is the entire
copy class. Each tight witness spans K. -/
theorem intersect (p : Mask α → Nat)
    (low : ∀ A, p A ≤ R.r A)
    (modular : ∀ A B, p (meet A B) + p (join A B) = p A + p B)
    (K A B : Mask α) (a : R.r (join A K) = p A)
    (b : R.r (join B K) = p B) :
    R.r (join (meet A B) K) = p (meet A B) := by
  have h := R.sub (join A K) (join B K)
  have i := R.mono (join (meet A B) K) (meet (join A K) (join B K))
    (fun _ u => u.elim (fun v => ⟨.inl v.1,.inl v.2⟩) (fun v => ⟨.inr v,.inr v⟩))
  have j := R.mono (join A B) (join (join A K) (join B K))
    (fun _ u => u.elim (fun v => .inl (.inl v)) (fun v => .inr (.inl v)))
  have l := R.mono (meet A B) (join (meet A B) K) (fun _ u => .inl u)
  have := modular A B
  have := low (join A B)
  have := low (meet A B)
  omega

def common (A : Mask α) (ws : List (Mask α)) : Mask α :=
  fun i => A i ∧ ∀ W ∈ ws, W i

theorem tight (p : Mask α → Nat)
    (low : ∀ A, p A ≤ R.r A)
    (modular : ∀ A B, p (meet A B) + p (join A B) = p A + p B)
    (K A : Mask α) (ws : List (Mask α))
    (a : R.r (join A K) = p A)
    (w : ∀ W ∈ ws, R.r (join W K) = p W) :
    R.r (join (common A ws) K) = p (common A ws) := by
  induction ws with
  | nil =>
    have e : common A [] = A := by funext i; simp [common]
    rwa [e]
  | cons B ws ih =>
    have e : common A (B :: ws) = meet (common A ws) B := by
      funext i
      simp [common,meet,and_comm,and_left_comm]
    rw [e]
    exact intersect R p low modular K _ _ (ih (fun W m => w W (by simp [m])))
      (w B (by simp))

/-- The witnesses may be different for every successful label.
The conclusion includes the factor q for forcing the sampling coin. -/
theorem majority (C : Mask α) (copies : β → Mask α)
    (xs : List β) (q : Nat) (hq : 3 ≤ q)
    (witness : ∀ x ∈ xs, ∃ (p : Mask α → Nat), ∃ A ws,
      (∀ U, p U ≤ R.r U) ∧
      (∀ U V, p (meet U V) + p (join U V) = p U + p V) ∧
      R.r (join A (copies x)) = p A ∧
      (∀ W ∈ ws, R.r (join W (copies x)) = p W) ∧
      le C (common A ws) ∧ p (common A ws) ≤ R.r C + 1)
    (wins : ((q+1)/2) * xs.length ≤ R.r (batches C copies xs)) :
    q * xs.length ≤ 4 * R.r C := by
  have bound : ∀ x ∈ xs, R.r (join C (copies x)) ≤ R.r C + 1 := by
    intro x hx
    obtain ⟨p,A,ws,low,modular,a,w,l,b⟩ := witness x hx
    have h := tight R p low modular (copies x) A ws a w
    have := R.mono (join C (copies x)) (join (common A ws) (copies x))
      (fun i u => u.elim (fun v => .inl (l i v)) Or.inr)
    omega
  have h := pack R C copies (fun _ => C) (fun _ => 1) xs
    (fun _ _ _ u => u) bound
  have ones : (xs.map (fun _ => 1 : β → Nat)).sum = xs.length := by
    clear wins witness bound h
    induction xs <;> simp_all [Nat.add_comm]
  rw [ones] at h
  have e := Nat.mul_le_mul_right xs.length (show q + 4 ≤ 4 * ((q+1)/2) by omega)
  rw [Nat.add_mul,Nat.mul_assoc] at e
  omega

end LinearMatroid.ProbePadding
