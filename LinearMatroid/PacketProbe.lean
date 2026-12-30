import LinearMatroid.ReleaseAlignment

/-! Charging extra contractions to the union of single-packet releases. -/
namespace LinearMatroid.PacketProbe
open Classical Repair LocalOrder
noncomputable section
variable {ι α : Type}

def force (J : List ι) (s : Mask ι) : Mask ι := fun i => i ∈ J ∨ s i

theorem push (c : Nat) (xs : List ι) (nd : xs.Nodup) (i : ι) (hi : i ∈ xs)
    (f : Mask ι → Nat) :
    massD c xs (fun s => f (add i s)) ≤ (c+1) * massD c xs f := by
  have e := coin c xs nd i hi (fun s => f (add i s)) (by
    intro s
    rw [show add i (add i s) = add i s by funext j; simp [add]])
  rw [e]
  apply Nat.mul_le_mul_left
  apply Repair.mono
  intro s
  by_cases h : s i
  · have a : add i s = s := by
      funext j
      exact propext ⟨fun u => u.elim (fun z => z.symm ▸ h) id, Or.inr⟩
    simp [h,a]
  · simp [h]

def hit (f : Mask ι → Prop) (J : List ι) (s : Mask ι) :=
  f s ∧ ¬ f (force J s)

/-- A guard can inspect all coins outside J. The event Z may combine all
single releases, regardless of which lists are used as witnesses. -/
theorem charge (c : Nat) (xs : List ι) (nd : xs.Nodup)
    (f Z guard : Mask ι → Prop)
    (edge : ∀ i s, f s → ¬ f (add i s) → Z (add i s))
    (J : List ι) (sub : ∀ i ∈ J, i ∈ xs)
    (free : ∀ i ∈ J, ∀ s, guard (add i s) ↔ guard s) :
    massD c xs (fun s => if guard s ∧ hit f J s then 1 else 0) ≤
      ((c+1)^J.length - 1) * massD c xs (fun s => if guard s ∧ Z s then 1 else 0) := by
  induction J with
  | nil =>
    have a : ∀ s, force ([] : List ι) s = s := by intro s; funext j; simp [force]
    have z := plus c xs (fun _ => 0) (fun _ => 0)
    simp only [Nat.add_zero] at z
    simp [hit,a]; omega
  | cons i t ih =>
    have hi := sub i (by simp)
    have b := ih (fun j h => sub j (by simp [h])) (fun j h => free j (by simp [h]))
    let g := fun s => if guard s ∧ Z s then 1 else 0
    let u := fun s => if guard s ∧ hit f t s then 1 else 0
    let v := fun s => if guard s ∧ hit f (i::t) s then 1 else 0
    have pt : ∀ s, v s + g s ≤ g (add i s) + u (add i s) + (if s i then 0 else g s) := by
      intro s
      have a : force (i::t) s = force t (add i s) := by
        funext j; simp [force,add,or_assoc,or_left_comm]
      by_cases h : s i
      · have d : add i s = s := by
          funext j
          exact propext ⟨fun q => q.elim (fun z => z.symm ▸ h) id,Or.inr⟩
        simp [v,g,u,h,d,hit,a,Nat.add_comm]; split <;> simp_all
      · have w := edge i s
        simp only [v,g,u,h,ite_false,hit,a,free i (by simp)]
        grind
    have bound := Repair.mono c xs _ _ pt
    rw [plus,plus,plus] at bound
    have e := coin c xs nd i hi (fun s => g (add i s)) (by
      intro s
      rw [show add i (add i s) = add i s by funext j; simp [add]])
    have eq : (fun s => if s i then g (add i s) else 0) =
        (fun s => if s i then g s else 0) := by
      funext s
      split
      next h =>
        rw [show add i s = s by
          funext j
          exact propext ⟨fun q => q.elim (fun z => z.symm ▸ h) id,Or.inr⟩]
      next => rfl
    rw [eq] at e
    have splitg := plus c xs (fun s => if s i then g s else 0) (fun s => if s i then 0 else g s)
    rw [show (fun s => (if s i then g s else 0) + (if s i then 0 else g s)) = g by
      funext s; split <;> simp] at splitg
    have pu := Nat.le_trans (push c xs nd i hi u) (Nat.mul_le_mul_left (c+1) b)
    change massD c xs v ≤ ((c+1)^(t.length+1)-1) * massD c xs g
    have pos : 1 ≤ (c+1)^t.length := Nat.one_le_pow _ _ (by omega)
    rw [show (c+1)^(t.length+1)-1 = c + (c+1)*((c+1)^t.length-1) by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mul_sub, Nat.mul_one]
      have := Nat.mul_le_mul_left (c+1) pos
      rw [Nat.mul_one] at this
      omega, Nat.add_mul,Nat.mul_assoc]
    rw [Nat.add_mul,Nat.one_mul] at e
    have q := Nat.mul_le_mul_left c (show massD c xs (fun s => if s i then g s else 0) ≤ massD c xs g by omega)
    change massD c xs (fun s => u (add i s)) ≤ (c+1)*(((c+1)^t.length-1)*massD c xs g) at pu
    omega

def contracted (P : ι → Mask α) (s : Mask ι) : Mask α :=
  fun x => ∃ i, s i ∧ P i x

def wins (M : Rank α) (A : Mask α) (P : ι → Mask α) (x : α) (t : List α)
    (s : Mask ι) := pick M (contracted P s) A x t

def bonus (M : Rank α) (A : Mask α) (P : ι → Mask α) (x : α) (t : List α)
    (s : Mask ι) :=
  ∃ i, s i ∧ RankPath.fresh M A (contracted P s)
    (contracted P (fun j => s j ∧ j ≠ i)) x t

theorem probe (M : Rank α) (A : Mask α) (P : ι → Mask α) (x : α) (t : List α)
    (c : Nat) (xs : List ι) (nd : xs.Nodup) (J : List ι)
    (sub : ∀ i ∈ J, i ∈ xs) (guard : Mask ι → Prop)
    (free : ∀ i ∈ J, ∀ s, guard (add i s) ↔ guard s) :
    massD c xs (fun s => if guard s ∧ hit (wins M A P x t) J s then 1 else 0) ≤
      ((c+1)^J.length - 1) *
        massD c xs (fun s => if guard s ∧ bonus M A P x t s then 1 else 0) := by
  apply charge c xs nd _ _ guard _ J sub free
  intro i s w d
  refine ⟨i,Or.inl rfl,RankPath.persist M ?_ A x t w,d⟩
  rintro y ⟨j,⟨a,b⟩,p⟩
  exact ⟨j,a.resolve_left b,p⟩

/-- Only a rank drop between two cuts is needed to count hidden targets. -/
theorem window (M : Rank α) (A C : Mask α) (t u : List α) :
    tally (ReleaseAlignment.missed M A C) (u ++ t) + M.r (pool C A (u ++ t)) +
      M.r (seen A t) =
    tally (ReleaseAlignment.missed M A C) t + M.r (pool C A t) +
      M.r (seen A (u ++ t)) := by
  rw [ReleaseAlignment.prefixLoss,ReleaseAlignment.prefixLoss]
  omega

end
end LinearMatroid.PacketProbe

/-- Scale all expectations by a common denominator. A tenth of the mean
projected rank pays for twice the volume of the recursive calls. -/
theorem LinearMatroid.PacketProbe.budget (q hits bonus : Nat)
    (coverage : q ≤ 10240 * hits)
    (cost : 1023^2 * hits ≤ (1024^2 - 1023^2) * bonus) :
    2 * (2 * 11 * q) ≤ 1024 * bonus := by omega
