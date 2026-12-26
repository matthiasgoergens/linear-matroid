import LinearMatroid.Cover

/-! Exact error transfer for a fair half sample. -/
namespace LinearMatroid.ScaledPilot
open Classical
noncomputable section
variable {α : Type}

def samples : List α → List (Mask α)
  | [] => [fun _ => False]
  | x::t => samples t ++ (samples t).map (add x)

theorem inside {xs : List α} {s : Mask α} (hs : s ∈ samples xs) :
    ∀ y, s y → y ∈ xs := by
  induction xs generalizing s with
  | nil => simp [samples] at hs; subst s; simp
  | cons x t ih =>
    simp only [samples,List.mem_append,List.mem_map] at hs
    rcases hs with h | ⟨a,h,rfl⟩
    · exact fun y p => List.mem_cons_of_mem _ (ih h y p)
    · exact fun y p => List.mem_cons.mpr (Or.imp id (ih h y) p)

def wrong (M N : Rank α) (s : Mask α) (x : α) (t : List α) : Prop :=
  ¬ (takeItem M (fun _ => True) x t ↔ N.r (seen s t) < N.r (add x (seen s t)))

def score (M N : Rank α) (b : Bool) (xs : List α) (s : Mask α) :=
  tally (fun x t => (b = true → s x) ∧ wrong M N s x t) xs

theorem skip {x : α} {t : List α} (hx : x ∉ t) (s : Mask α) :
    seen (add x s) t = seen s t := by
  funext z
  by_cases h : z = x
  · subst z; simp [seen,hx]
  · simp [seen,add,h]

theorem away (M N : Rank α) (b : Bool) (xs : List α) (s : Mask α)
    (x : α) (hx : x ∉ xs) : score M N b xs (add x s) = score M N b xs s := by
  induction xs with
  | nil => rfl
  | cons y t ih =>
    simp only [List.mem_cons, not_or] at hx
    have a : add x s y ↔ s y := by simp [add,Ne.symm hx.1]
    specialize ih hx.2
    unfold score at *
    rw [tally,tally,ih]
    by_cases k : b = true → s y <;> by_cases w : wrong M N s y t <;>
      simp [wrong,skip hx.2,a,k] at * <;> split <;> simp_all

theorem pair (M N : Rank α) (x : α) (t : List α) (hx : x ∉ t)
    (s : Mask α) (hs : s ∈ samples t) :
    score M N false (x::t) s + score M N false (x::t) (add x s) +
      4 * score M N true t s =
    2 * (score M N true (x::t) s + score M N true (x::t) (add x s)) +
      2 * score M N false t s := by
  have h : ¬s x := fun p => hx (inside hs x p)
  have p : add x s x := Or.inl rfl
  have a := away M N true t s x hx
  have b := away M N false t s x hx
  unfold score at *
  by_cases w : wrong M N s x t <;>
    simp [tally,h,p,wrong,skip hx] at w a b ⊢ <;> simp [w] <;> omega

theorem transfer (M N : Rank α) (xs : List α) (nd : xs.Nodup) :
    ((samples xs).map (score M N false xs)).sum =
      2 * ((samples xs).map (score M N true xs)).sum := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp nd
    specialize ih ht
    have aux (ss : List (Mask α)) (h : ∀ s ∈ ss, s ∈ samples t) :
        ((ss ++ ss.map (add x)).map (score M N false (x::t))).sum +
        4 * (ss.map (score M N true t)).sum =
        2 * ((ss ++ ss.map (add x)).map (score M N true (x::t))).sum +
        2 * (ss.map (score M N false t)).sum := by
      induction ss with
      | nil => simp
      | cons s ss e =>
        specialize e fun y hy => h y (List.mem_cons_of_mem _ hy)
        have := pair M N x t hx s (h s (by simp))
        simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at e ⊢
        omega
    specialize aux (samples t) fun _ a => a
    rw [samples]
    omega
end
end LinearMatroid.ScaledPilot

namespace LinearMatroid.ScaledPilot

/-- Hidden capacity closest to the scaled public capacity that both
admits the sampled paths and reserves room for all omitted paths. -/
def clamp (q x c f : Nat) := max x (min q (x + (c - f)))

theorem glue (q x c f : Nat) (used : f ≤ c) (sample : x ≤ f) :
    x ≤ clamp q x c f ∧ clamp q x c f + (f - x) ≤ c := by
  unfold clamp
  omega

/-- At a scale 1/d with load below d, only sampled paths can
contribute to the capacity error. -/
theorem light (c f d x : Nat) (used : f ≤ c) (small : f < d) :
    let q := c / d
    clamp q x c f ≤ q + x ∧ q ≤ clamp q x c f := by
  have h : c / d < c - f + 1 := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr
    have := Nat.mul_le_mul_left (c-f) (show 1 ≤ d by omega)
    rw [Nat.add_mul,Nat.one_mul]
    omega
  dsimp only [clamp]
  rw [Nat.min_eq_left (show c/d ≤ x + (c-f) by omega)]
  exact ⟨Nat.max_le.mpr ⟨(Nat.le_add_left _ _), (Nat.le_add_right _ _)⟩, Nat.le_max_right _ _⟩

/-- The public capacity is within one unit of sampled load plus
a permissible share of slack, apart from the load fluctuation.
The bound is in units of 1/d to avoid real arithmetic. -/
theorem deviation (c f d x : Nat) (used : f ≤ c) (hd : 0 < d) :
    let q := c / d
    d * clamp q x c f ≤ d * q + (d * x - f) + d ∧
    d * q ≤ d * clamp q x c f + (f - d * x) := by
  have lo := Nat.div_add_mod c d
  have hi := Nat.mod_lt c hd
  have h := Nat.mul_le_mul_right (c-f) (show 1 ≤ d by omega)
  rw [Nat.one_mul] at h
  dsimp only [clamp]
  by_cases low : c/d ≤ x + (c-f)
  · rw [Nat.min_eq_left low]
    by_cases high : x ≤ c/d
    · rw [Nat.max_eq_right high]; omega
    · rw [Nat.max_eq_left (show c/d ≤ x by omega)]
      have := Nat.mul_le_mul_left d (show c/d ≤ x by omega)
      omega
  · rw [Nat.min_eq_right (show x + (c-f) ≤ c/d by omega),
        Nat.max_eq_right (show x ≤ x + (c-f) by omega)]
    have e := Nat.mul_le_mul_left d (show x + (c-f) ≤ c/d by omega)
    rw [Nat.mul_add] at e ⊢
    omega
end LinearMatroid.ScaledPilot
