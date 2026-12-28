import LinearMatroid.AdaptiveTrees

/-! A shared stream samples many local neighbourhoods. In the ghost
sample test independently swap the two columns of each row. -/
namespace LinearMatroid.ScopePrices
open Classical
noncomputable section

/-- Each row describes membership in a fixed range of scopes.
Count column swaps missing the range in front and seeing at
least k hits in back. -/
def ways : List (Bool × Bool) → Nat → Nat
  | [], k => if k = 0 then 1 else 0
  | (a,b)::xs,k =>
      (if a then 0 else ways xs (k - b.toNat)) +
      (if b then 0 else ways xs (k - a.toNat))

theorem ghost (xs : List (Bool × Bool)) (k : Nat) :
    2^k * ways xs k ≤ 2^xs.length := by
  induction xs generalizing k with
  | nil => cases k <;> simp [ways]
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    have h := ih k
    have g := ih (k-1)
    rw [List.length_cons,Nat.pow_succ]
    cases a <;> cases b <;> simp [ways,Nat.mul_add]
    all_goals
      cases k with
      | zero => simp at *; omega
      | succ k =>
        simp only [Nat.succ_sub_one,Nat.pow_succ] at *
        simp only [Nat.mul_right_comm (2^k) 2] at *
        omega

theorem union (traces : List (List (Bool × Bool))) (m k : Nat)
    (len : ∀ xs ∈ traces, xs.length = m) :
    2^k * (traces.map (fun xs => ways xs k)).sum ≤ traces.length * 2^m := by
  induction traces with
  | nil => simp
  | cons xs rest ih =>
    have h := ghost xs k
    rw [len xs (by simp)] at h
    specialize ih (fun ys hy => len ys (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.succ_mul]
    omega

/- Restrict a common stream to the first m incident entries at each
label. Taking the union of the local lists pays at most m per label
if only the selecting labels are included in that copy of a scope.
For hitting at both ends one needs a shared prefix on their union. -/
variable {α : Type}

def first (incident : α → Bool) (m : Nat) (xs : List α) :=
  (xs.filter incident).take m

theorem subFirst {a : α} (f g : α → Bool) (m : Nat) (xs : List α)
    (sub : ∀ i, f i = true → g i = true) (ha : f a = true)
    (mem : a ∈ first g m xs) : a ∈ first f m xs := by
  unfold first at *
  induction xs generalizing m with
  | nil => simp at mem
  | cons b bs ih =>
    cases m with
    | zero => simp at mem
    | succ m =>
      by_cases fb : f b = true
      · simp [fb,sub b fb] at mem ⊢
        exact mem.imp_right (ih m)
      · by_cases gb : g b = true
        · simp [gb] at mem
          rcases mem with eq|mem
          · subst b; contradiction
          simp only [List.filter_cons,fb]
          exact List.take_subset_take_left _ (Nat.le_succ m) (ih m mem)
        · simp [fb,gb] at mem ⊢
          exact ih _ mem

/-- After designating sources and targets, sort by the known
chain witnesses. At a cut of this layout all forward requests
across it can be completed to a rectangle. -/
theorem rectangle {V : Type} (u l w : V → Nat) (a b x y : V)
    (up : w a ≤ u a) (down : l y ≤ w y)
    (cut : u a < l y) (up' : w x ≤ u x) (down' : l b ≤ w b)
    (cut' : u x < l b) : w a < w y ∧ w x < w b := by omega

end
end LinearMatroid.ScopePrices
