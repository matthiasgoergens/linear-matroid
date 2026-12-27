import LinearMatroid.BlockPilot
import LinearMatroid.RowSketch

/-! Sample complete hidden terms. A common tight support is retained
at every prefix after correcting the sampled imbalance. -/
namespace LinearMatroid.AtomPilot
open BlockPilot SplitWidth ProjectedVariation Classical
noncomputable section
variable {α β : Type}

structure Term (α β : Type) where
  cost : Mask α → Mask β → Int
  pay : Mask α → Int
  flow : β → Int

abbrev Parts (α β : Type) := List (Term α β)
def cost (ts : Parts α β) (X : Mask α) (z : Mask β) :=
  (ts.map (fun t => t.cost X z)).sum
def pay (ts : Parts α β) (X : Mask α) := (ts.map (fun t => t.pay X)).sum
def imbalance (ts : Parts α β) (i : β) := (ts.map (fun t => t.flow i)).sum

def slack (bits : List β) (X : Mask α) (z : Mask β) (t : Term α β) :=
  t.cost X z - t.pay X - price t.flow bits z

theorem account (ts : Parts α β) (bits : List β) (X : Mask α) (z : Mask β) :
    cost ts X z = pay ts X + price (imbalance ts) bits z +
      (ts.map (slack bits X z)).sum := by
  induction ts with
  | nil =>
    simp [cost,pay,price,imbalance]
    symm
    induction bits <;> simp_all
  | cons t ts ih =>
    have h : price (imbalance (t::ts)) bits z =
        price t.flow bits z + price (imbalance ts) bits z := by
      clear ih
      induction bits with
      | nil => simp [price]
      | cons i bits ih =>
        simp only [price,List.map_cons,List.sum_cons] at *
        by_cases e : z i <;> simp [e,imbalance] at * <;> omega
    rw [h,show cost (t::ts) X z = t.cost X z + cost ts X z by simp [cost],
        show pay (t::ts) X = t.pay X + pay ts X by simp [pay],ih,List.map_cons,List.sum_cons]
    unfold slack
    omega

theorem sumNonneg (ts : List α) (f : α → Int) (h : ∀ t ∈ ts, 0 ≤ f t) :
    0 ≤ (ts.map f).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have := h t (by simp)
    have := ih (fun i e => h i (by simp [e]))
    rw [List.map_cons,List.sum_cons]; omega

theorem subsum (ts : List α) (f : α → Int) (h : ∀ t ∈ ts, 0 ≤ f t)
    (tight : (ts.map f).sum = 0) (t : α) (mem : t ∈ ts) : f t = 0 := by
  induction ts with
  | nil => simp at mem
  | cons x xs ih =>
    have := h x (by simp)
    have r : ∀ i ∈ xs, 0 ≤ f i := fun i e => h i (by simp [e])
    have := sumNonneg xs f r
    rw [List.map_cons,List.sum_cons] at tight
    rcases List.mem_cons.mp mem with e|e
    · subst t; omega
    exact ih r (by omega) e

theorem preserve (all kept : Parts α β) (bits : List β) (X : Mask α)
    (sub : ∀ t ∈ kept, t ∈ all)
    (low : ∀ z, ∀ t ∈ all, 0 ≤ slack bits X z t)
    (balanced : ∀ i, imbalance all i = 0)
    (tight : ∃ z, cost all X z = pay all X) :
    Opt (fun z => cost kept X z - price (imbalance kept) bits z) (pay kept X) := by
  apply corrected
  · intro z
    have := sumNonneg kept (slack bits X z) (fun t e => low z t (sub t e))
    rw [account kept bits]; omega
  obtain ⟨z,e⟩ := tight
  rw [account all bits] at e
  have p : price (imbalance all) bits z = 0 := by
    clear e low
    induction bits <;> simp_all [price]
  have h := subsum all (slack bits X z) (low z) (by omega)
  refine ⟨z,?_⟩
  rw [account kept bits]
  have r : (kept.map (slack bits X z)).sum = 0 := by
    have s : ∀ t ∈ kept, slack bits X z t = 0 := fun t m => h t (sub t m)
    clear sub
    induction kept with
    | nil => simp
    | cons t ts ih =>
      rw [List.map_cons,List.sum_cons,s t (by simp),ih (fun x m => s x (by simp [m]))]
      simp
  omega

/-- Second moment at one bit, with arbitrary signed rational supports. -/
def second (p : Rat) : List Rat → Rat → Rat
  | [], z => z*z
  | a::xs, z => (1-p)*second p xs z + p*second p xs (z+a)

theorem variance (p : Rat) (xs : List Rat) (z : Rat) :
    second p xs z = (z+p*xs.sum)^2 + p*(1-p)*(xs.map (fun a => a*a)).sum := by
  induction xs generalizing z with
  | nil => simp [second]; grind
  | cons a xs ih =>
    rw [second,ih,ih,List.sum_cons,List.map_cons,List.sum_cons]
    grind

end
end LinearMatroid.AtomPilot
