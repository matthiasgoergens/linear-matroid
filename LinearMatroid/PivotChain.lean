import LinearMatroid.Cover

/-! Charge synchronized changes of pivotal partner to the singleton steps.
U is the union of the two prefixes. n counts fresh labels in it. -/
namespace LinearMatroid.PivotChain
open Classical
variable {α : Type} {M : Rank α} {x y z : α} {U : Mask α}

/-- Above a pivotal prefix, either member spans the other. -/
def linked (M : Rank α) (U : Mask α) (x y : α) :=
  (¬M.r (add x U) < M.r (add y (add x U))) ∧
  (¬M.r (add y U) < M.r (add x (add y U)))

theorem lift {S : Mask α} (sub : Sub S U) (a : linked M S x y) : linked M U x y :=
  ⟨fun w => a.1 (Rank.smaller (fun i h => h.imp_right (sub i)) w),
   fun w => a.2 (Rank.smaller (fun i h => h.imp_right (sub i)) w)⟩

noncomputable def fresh (U : Mask α) (x : α) : Nat := if U x then 0 else 1

theorem pair (a : linked M U x y) :
    2*M.r (add y (add x U)) ≤ 2*M.r U + fresh U x + fresh U y := by
  have low := a.1
  have := M.step x U
  unfold fresh
  by_cases u : U x
  · have e : add x U = U := by
      funext i; exact propext ⟨fun h => h.elim (fun t => t.symm ▸ u) id,Or.inr⟩
    rw [e] at low ⊢
    omega
  by_cases v : U y
  · have e : add y U = U := by
      funext i; exact propext ⟨fun h => h.elim (fun t => t.symm ▸ v) id,Or.inr⟩
    have b := a.2
    rw [e] at b
    omega
  simp only [u,v,ite_false]; omega

theorem meet (a : linked M U x y) (b : linked M U x z) :
    2*M.r (add z (add y (add x U))) + 1 ≤ 2*M.r U + 1 + fresh U y + fresh U z := by
  have d : ¬M.r (add y (add x U)) < M.r (add z (add y (add x U))) :=
    fun w => b.1 (Rank.smaller (fun _ h => Or.inr h) w)
  have u := a.1
  have := M.step x U
  unfold fresh
  by_cases v : U y
  · have e : add y U = U := by
      funext i; exact propext ⟨fun h => h.elim (fun t => t.symm ▸ v) id,Or.inr⟩
    have h := a.2
    rw [e] at h
    omega
  by_cases w : U z
  · have e : add z U = U := by
      funext i; exact propext ⟨fun h => h.elim (fun t => t.symm ▸ w) id,Or.inr⟩
    have h := b.2
    rw [e] at h
    omega
  simp only [v,w,ite_false]; omega

/-- Indices record union, union size, singleton winners and marked meetings. -/
inductive Sweep (M : Rank α) : Mask α → Nat → Nat → Nat → Prop
  | start : Sweep M (fun _ => False) 0 0 0
  | single {U n s k x} (t : Sweep M U n s k) (w : Nat)
      (h : M.r (add x U) ≤ M.r U + w) :
      Sweep M (add x U) (n + fresh U x) (s+w) k
  | two {U n s k x y} (t : Sweep M U n s k) (ne : x ≠ y) (a : linked M U x y) :
      Sweep M (add y (add x U)) (n + fresh U x + fresh U y) s k
  | three {U n s k x y z} (t : Sweep M U n s k) (u : ¬U x)
      (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (a : linked M U x y) (b : linked M U x z) :
      Sweep M (add z (add y (add x U))) (n + 1 + fresh U y + fresh U z) s (k+1)

theorem account {n s k : Nat} (t : Sweep M U n s k) :
    2*M.r U + k ≤ n + s := by
  induction t with
  | start => simp [M.zero]
  | @single S _ _ _ i _ _ _ ih =>
    have := M.step i S
    unfold fresh
    by_cases h : S i
    · have e : add i S = S := by
        funext j; exact propext ⟨fun a => a.elim (fun t => t.symm ▸ h) id,Or.inr⟩
      rw [e]; omega
    simp only [h,ite_false]; omega
  | two _ _ a ih => have := pair a; omega
  | three _ _ _ _ _ a b ih => have := meet a b; omega

theorem limit {n w l k : Nat} (t : Sweep M U n (w+w) k)
    (rank : 2*M.r U + l = n + w) : k ≤ w+l := by
  have := account t
  omega

end LinearMatroid.PivotChain
