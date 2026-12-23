import LinearMatroid.TwoFeasible
import LinearMatroid.TwoPolynomial

/-! A node is represented by the set of its reachable leaves. Multiple
paths to a leaf count once. A quota applies to both parents of a shared
leaf. The compatibility condition concerns the unweighted supports. -/
namespace LinearMatroid.DagQuota
open Offline Comparison
open TwoFamily (Rule Allows Attainable Member Laminar)

/-- Every pair of supports misses one of the four Boolean regions. -/
def Compatible (xs : IDs) (rs : List Rule) :=
  ∀ a ∈ rs, ∀ b ∈ rs, ∃ i j : Bool, ∀ x ∈ xs, a.mem x ≠ i ∨ b.mem x ≠ j

/-- Choose the side of every split which excludes the same pivot. If
a lower bound exceeds k, encode an impossible interval even when k=0. -/
def orient (z k : Nat) (r : Rule) : Rule :=
  if r.mem z then
    ⟨fun x => !r.mem x, if r.lo ≤ k then k-r.hi else k+1, k-r.lo⟩
  else r

def rules (xs : IDs) (rs : List Rule) (k : Nat) :=
  rs.map (orient (xs.headD 0) k)

variable {xs : IDs} {rs : List Rule} {k : Nat}

private theorem region (z k : Nat) (a b : Rule)
    (h : ∃ i j : Bool, ∀ x ∈ xs, a.mem x ≠ i ∨ b.mem x ≠ j) :
    ∃ i j : Bool, ∀ x ∈ xs, (orient z k a).mem x ≠ i ∨ (orient z k b).mem x ≠ j := by
  obtain ⟨i,j,h⟩ := h
  refine ⟨if a.mem z then !i else i,if b.mem z then !j else j,?_⟩
  intro x hx
  specialize h x hx
  cases ha : a.mem z <;> cases hb : b.mem z <;> simp [orient,ha,hb] <;> grind

theorem laminar (c : Compatible xs rs) (k : Nat) : Laminar xs (rules xs rs k) := by
  intro u hu v hv
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hb
  let z := xs.headD 0
  obtain ⟨i,j,h⟩ := region z k r s (c r hr s hs)
  cases i <;> cases j
  · cases xs with
    | nil => exact .inl (by simp [Family.Inside])
    | cons x xs =>
      have zero (a : Rule) : (orient z k a).mem z = false := by
        cases e : a.mem z <;> simp [orient,e]
      have no := h z (by simp [z])
      simp [zero] at no
  · exact .inr (.inl (fun x hx eq => by
      have := (h x hx).resolve_right (by exact fun f => f eq)
      simp at this; exact this))
  · exact .inl (fun x hx eq => by
      have := (h x hx).resolve_left (by exact fun f => f eq)
      simp at this; exact this)
  · exact .inr (.inr (fun x hx eq => (h x hx).resolve_left (by exact fun f => f eq)))

private theorem complement (ys : IDs) (p : Test) :
    ys.countP p + ys.countP (fun x => !p x) = ys.length := by
  induction ys with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h] <;> omega

theorem allows_iff (xs : IDs) (rs : List Rule) {ys : IDs} (len : ys.length = k) :
    Allows (rules xs rs k) ys ↔ Allows rs ys := by
  have one (r : Rule) :
      (orient (xs.headD 0) k r).ok (ys.countP (orient (xs.headD 0) k r).mem) ↔
        r.ok (ys.countP r.mem) := by
    have := complement ys r.mem
    unfold orient
    split
    · simp only [Rule.ok]
      split <;> omega
    · rfl
  constructor
  · exact fun h r hr => (one r).mp (h _ (List.mem_map_of_mem hr))
  · intro h a ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    exact (one r).mpr (h r hr)

theorem attainable_iff : Attainable xs (rules xs rs k) k ↔ Attainable xs rs k := by
  constructor
  · rintro ⟨a,h,e⟩
    exact ⟨a,(allows_iff xs rs e).mp h,e⟩
  · rintro ⟨a,h,e⟩
    exact ⟨a,(allows_iff xs rs e).mpr h,e⟩

theorem member_iff {b : IDs} : Member xs (rules xs rs k) k b ↔ Member xs rs k b := by
  unfold Member
  by_cases e : b.length = k
  · rw [allows_iff xs rs e]
  · simp [e]

open Two.Direct

def solve (xs : IDs) (rs : List Rule) (k : Nat) (le : Oracle) :=
  flat xs (rules xs rs k) k le

theorem solve_correct (nd : xs.Nodup) (c : Compatible xs rs)
    (ok : Attainable xs rs k) (le : Oracle) (ord : WeakOrder xs le) :
    let a := solve xs rs k le
    a.calls ≤ 35*xs.length ∧ Member xs rs k a.val ∧
      ∀ b, Member xs rs k b → Dominates xs le a.val b := by
  obtain ⟨q,h,d⟩ := flat_oracle nd (laminar c k) (attainable_iff.mpr ok) le ord
  exact ⟨q,member_iff.mp h,fun b hb => d b (member_iff.mpr hb)⟩

private def search (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | j+1 => if p (j+1) then j+1 else search p j

private theorem search_spec (p : Nat → Bool) (n j : Nat) (hj : j ≤ n) (yes : p j = true) :
    p (search p n) = true ∧ j ≤ search p n := by
  induction n with
  | zero =>
    have : j = 0 := by omega
    subst j
    exact ⟨yes,Nat.le_refl _⟩
  | succ n ih =>
    rw [search]
    split
    · exact ⟨by assumption,hj⟩
    next no =>
      have : j ≠ n+1 := fun e => no (e ▸ yes)
      exact ih (by omega)

/-- Reorient the numerical intervals at each candidate size. The
supports are unchanged. This search never examines priorities. -/
def rank (xs : IDs) (rs : List Rule) :=
  search (fun k => TwoFamily.feasible xs (rules xs rs k) k) xs.length

theorem rank_spec (nd : xs.Nodup) (c : Compatible xs rs) {j : Nat}
    (f : Attainable xs rs j) :
    Attainable xs rs (rank xs rs) ∧ j ≤ rank xs rs := by
  have iff (k : Nat) : TwoFamily.feasible xs (rules xs rs k) k = true ↔ Attainable xs rs k :=
    (TwoFamily.feasible_iff nd (laminar c k)).trans attainable_iff
  have len : j ≤ xs.length := by
    obtain ⟨a,_,e⟩ := f
    rw [←e]
    exact List.length_filter_le ..
  obtain ⟨ok,h⟩ := search_spec (fun k => TwoFamily.feasible xs (rules xs rs k) k)
    xs.length j len ((iff j).mpr f)
  exact ⟨(iff _).mp ok,h⟩

def maximum (xs : IDs) (rs : List Rule) (le : Oracle) := solve xs rs (rank xs rs) le

theorem maximum_correct (nd : xs.Nodup) (c : Compatible xs rs)
    (f : ∃ j, Attainable xs rs j) (le : Oracle) (ord : WeakOrder xs le) :
    let a := maximum xs rs le
    a.calls ≤ 35*xs.length ∧ Member xs rs (rank xs rs) a.val ∧
      (∀ j, Attainable xs rs j → j ≤ rank xs rs) ∧
      ∀ b, Member xs rs (rank xs rs) b → Dominates xs le a.val b := by
  obtain ⟨_,feas⟩ := f
  obtain ⟨q,m,d⟩ := solve_correct nd c (rank_spec nd c feas).1 le ord
  exact ⟨q,m,fun _ h => (rank_spec nd c h).2,d⟩

end LinearMatroid.DagQuota
