import Std

/-! A single-node improvement suffices for a three-factor packing.
The two resources are rows and targets. No matroid hypotheses enter
once the local avoidance bounds have been established. -/
namespace LinearMatroid.PacketJoint
variable {ι α : Type}

structure Block (α : Type) where
  rows : List α
  targets : List α
  equal : rows.length = targets.length

abbrev Plan (ι α : Type) := ι → Block α

def cost (vs : List ι) (a : Plan ι α) := (vs.map fun v => (a v).rows.length).sum

def apart (b c : Block α) :=
  (∀ x ∈ b.rows, x ∉ c.rows) ∧ (∀ x ∈ b.targets, x ∉ c.targets)

theorem symm {b c : Block α} (h : apart b c) : apart c b :=
  ⟨fun x hx hy => h.1 x hy hx, fun x hx hy => h.2 x hy hx⟩

def packing (ok : ι → Block α → Prop) (a : Plan ι α) :=
  (∀ v, ok v (a v)) ∧ ∀ v w, v ≠ w → apart (a v) (a w)

theorem improve [DecidableEq ι] (vs : List ι) {a : Plan ι α}
    {ok : ι → Block α → Prop} (ha : packing ok a)
    (best : ∀ b, packing ok b → cost vs b ≤ cost vs a)
    (v : ι) (hv : v ∈ vs) (c : Block α) (hc : ok v c)
    (free : ∀ w, apart c (a w)) : c.rows.length ≤ (a v).rows.length := by
  let b : Plan ι α := fun i => if i = v then c else a i
  have hb : packing ok b := by
    constructor
    · intro i; by_cases eq : i = v
      · subst i; simpa [b] using hc
      · simpa [b,eq] using ha.1 i
    · intro i j ne
      by_cases e : i = v
      · subst i; simpa [b, Ne.symm ne] using free j
      by_cases f : j = v
      · subst j; simpa [b,e] using symm (free i)
      simpa [b,e,f] using ha.2 i j ne
  apply Nat.le_of_not_gt
  intro gt
  have bigger (l : List ι) : cost l a ≤ cost l b ∧
      (v ∈ l → cost l a < cost l b) := by
    induction l with
    | nil => simp [cost]
    | cons i l ih =>
      by_cases eq : i = v
      · subst i; simp [cost,b] at *; omega
      · simp [cost,b,eq,Ne.symm eq] at *; omega
  exact Nat.not_lt_of_ge (best b hb) ((bigger vs).2 hv)

theorem bound [DecidableEq ι] (vs : List ι) {a : Plan ι α}
    {ok : ι → Block α → Prop} (ha : packing ok a)
    (best : ∀ b, packing ok b → cost vs b ≤ cost vs a)
    (b : Plan ι α) (localOk : ∀ v, ok v (b v))
    (free : ∀ v w, apart (b v) (a w))
    (d : Nat) (avoid : d ≤ 2 * cost vs a + cost vs b) :
    d ≤ 3 * cost vs a := by
  have step := fun v hv => improve vs ha best v hv (b v) (localOk v) (free v)
  have le (l : List ι) (sub : l ⊆ vs) : cost l b ≤ cost l a := by
    induction l with
    | nil => simp [cost]
    | cons v l ih =>
      have h := step v (sub (by simp))
      have t := ih (fun _ hx => sub (List.mem_cons_of_mem _ hx))
      simp only [cost,List.map_cons,List.sum_cons] at *
      omega
  have := le vs (fun _ h => h)
  omega
end LinearMatroid.PacketJoint
