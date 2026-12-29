import LinearMatroid.Cover

/-! Positive errors at a late legal insertion of the cover packets. -/
namespace LinearMatroid.FrontierRepair
open Classical
noncomputable section
variable {α : Type}

def pool (base : Mask α) (xs : List α) : Mask α := fun x => base x ∨ x ∈ xs

def raises (M : Rank α) (x : α) (S : Mask α) := M.r S < M.r (add x S)

/-- The base contains late predecessors outside the packet. A and T
supply the larger predecessor sets in the reference and actual lifts.
Lists put cheaper elements at the tail. -/
theorem step (M : Rank α) (base : Mask α) (xs : List α)
    (A T : α → Mask α) (B G : Mask α)
    (before : ∀ x t, (∃ pre, xs = pre ++ x::t) →
      Sub (pool base t) (A x) ∧ Sub (pool base t) (T x))
    (ref : ∀ x ∈ xs, B x → raises M x (A x))
    (actual : ∀ x ∈ xs, G x → raises M x (T x)) :
    M.r base + sizeOfMask B xs + sizeOfMask (fun x => G x ∧ ¬B x) xs ≤
      M.r (pool base xs) := by
  induction xs with
  | nil =>
    rw [show pool base [] = base by funext x; simp [pool]]
    simp [sizeOfMask,tally]
  | cons x xs ih =>
    specialize ih (fun y t h => by
      obtain ⟨pre,e⟩ := h
      exact before y t ⟨x::pre,by simp [e]⟩)
      (fun y h => ref y (by simp [h])) (fun y h => actual y (by simp [h]))
    obtain ⟨a,b⟩ := before x xs ⟨[],rfl⟩
    have l (h : B x) := Rank.smaller a (ref x (by simp) h)
    have r (h : G x) := Rank.smaller b (actual x (by simp) h)
    rw [show pool base (x::xs) = add x (pool base xs) by
      funext z; simp [pool,add]; grind]
    have := (M.step x (pool base xs)).1
    simp only [sizeOfMask,tally] at *
    by_cases h : B x
    · have := l h
      simp [h]; omega
    by_cases g : G x
    · have := r g
      simp [h,g]; omega
    simp [h,g]; omega

theorem increments (oldRank beforeRank newRank oldCount paid missed : Nat)
    (prior : oldCount ≤ oldRank) (extra : oldRank ≤ beforeRank)
    (scan : beforeRank + paid + missed ≤ newRank) :
    oldRank - oldCount + missed ≤ newRank - (oldCount + paid) := by omega

/-- Equal counts on the exceptional packets give uniqueness on
the remaining packets by mutual prefix dominance. -/
theorem counts (a b : α → Nat) (xs : List α)
    (tight : ∀ ys, (∃ zs, xs = ys ++ zs) →
      (ys.map a).sum ≤ (ys.map b).sum ∧ (ys.map b).sum ≤ (ys.map a).sum) :
    xs.map a = xs.map b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := tight [x] ⟨xs,rfl⟩
    simp at h
    have e : a x = b x := by omega
    rw [List.map_cons,List.map_cons,e,ih]
    intro ys t
    obtain ⟨zs,rfl⟩ := t
    simpa [e] using tight (x::ys) ⟨zs,rfl⟩

/-- A packet assigned to the earliest available successor is in
an owner prefix exactly when some eligible successor is there. -/
theorem assign (le : α → α → Prop) (w : α → Nat) (A : Mask α)
    (x owner : α) (member : A owner) (ok : le x owner)
    (least : ∀ y, A y → le x y → w owner ≤ w y) (i : Nat) :
    w owner ≤ i ↔ ∃ y, A y ∧ le x y ∧ w y ≤ i :=
  ⟨fun h => ⟨owner,member,ok,h⟩,fun ⟨y,m,l,h⟩ => Nat.le_trans (least y m l) h⟩

/-- All sizes may be expected values scaled by a common denominator. -/
theorem keys (u n c s a last : Nat) (split : n ≤ 2*u) (cap : 1048576*c ≤ u)
    (samples : 256*s ≤ 2*n) (survive : a ≤ 512*c) (final : last ≤ 3*c) :
    32*(s+a+last) ≤ u := by omega

end
end LinearMatroid.FrontierRepair
