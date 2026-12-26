import LinearMatroid.HalfGraph

/-! Selecting generic representatives of flats, then identifying all
independent subsets by slot assignment. See LAMINAR_OBSTRUCTIONS.md. -/
namespace LinearMatroid.SlotColumns
open Classical Freeze FlatPacking
variable {α : Type}
def inside (ys : List α) : Mask α := fun y => y ∈ ys
def Closed (M : Rank α) (H : Mask α) (z : α) := M.r (add z H) = M.r H
def Spans (M : Rank α) (H D : Mask α) := ∀ z, D z → Closed M H z

section
variable (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
include xs full

theorem absorb {H D : Mask α} (s : Spans M H D) : M.r (join H D) = M.r H := by
  let O : Mask α := fun _ => False
  have eq : join H O = H := by funext i; simp [join,O]
  have le := HalfGraph.late M xs full H O D (by
    intro y dy
    rw [eq]
    exact s y dy)
  have e := expansion M xs full H D
  unfold inc at le
  rw [eq] at le
  omega

theorem through {H D : Mask α} (s : Spans M H D) {z : α} (c : Closed M D z) :
    Closed M H z := by
  have e := absorb M xs full s
  have u := M.diminish z D (join H D) (fun _ h => .inr h)
  have q := HalfGraph.mono M xs full (X := add z H) (Y := add z (join H D))
    (fun _ h => h.imp_right Or.inl)
  have := M.step z H
  unfold Closed at *
  omega

/-- If d candidates together span the slot set, a test not spanning
the slots rejects fewer than d candidates, even with off-branch labels. -/
theorem few (pool : List α) (D H : Mask α) (d : Nat)
    (rich : ∀ ys : List α, ys ⊆ pool → ys.Nodup → ys.length = d → Spans M (inside ys) D)
    (nd : pool.Nodup) (bad : ¬ Spans M H D) :
    (pool.filter (fun z => decide (Closed M H z))).length < d := by
  let ys := pool.filter (fun z => decide (Closed M H z))
  apply Nat.lt_of_not_ge
  intro enough
  have sub : ys.take d ⊆ ys := List.take_subset d ys
  have s := rich (ys.take d) (List.Subset.trans sub List.filter_sublist.subset)
    ((nd.filter _).take) (by rw [List.length_take]; exact Nat.min_eq_left enough)
  have inner : Spans M H (inside (ys.take d)) := by
    intro z hz
    exact of_decide_eq_true (List.mem_filter.mp (sub hz)).2
  exact bad (fun z hz => through M xs full inner (s z hz))

omit xs full in
private theorem splitCount (ys : List α) (f : α → Bool) :
    (ys.filter f).length + (ys.filter (fun x => !f x)).length = ys.length := by
  induction ys with
  | nil => rfl
  | cons x ys ih =>
    cases h : f x <;> simp [h] <;> omega

theorem choose (tests : List (Mask α)) (pool : List α) (D : Mask α) (d : Nat)
    (own : ∀ z ∈ pool, Closed M D z)
    (rich : ∀ ys : List α, ys ⊆ pool → ys.Nodup → ys.length = d → Spans M (inside ys) D)
    (nd : pool.Nodup) (enough : tests.length * d < pool.length) :
    ∃ z ∈ pool, ∀ H ∈ tests, Closed M H z ↔ Spans M H D := by
  induction tests generalizing pool with
  | nil =>
    obtain ⟨z,m⟩ := List.exists_mem_of_ne_nil pool (by intro e; simp [e] at enough)
    exact ⟨z,m,by simp⟩
  | cons H tests ih =>
    rw [List.length_cons,Nat.succ_mul] at enough
    by_cases s : Spans M H D
    · obtain ⟨z,m,g⟩ := ih pool own rich nd (by omega)
      refine ⟨z,m,?_⟩
      intro K k
      rcases List.mem_cons.mp k with rfl|a
      · exact iff_of_true (through M xs full s (own z m)) s
      · exact g K a
    let f := fun z => decide (Closed M H z)
    let keep := pool.filter (fun z => !f z)
    have sub : keep ⊆ pool := List.filter_sublist.subset
    have small : (pool.filter f).length < d := few M xs full pool D H d rich nd s
    have cnt : (pool.filter f).length + keep.length = pool.length := splitCount pool f
    obtain ⟨z,m,g⟩ := ih keep (fun x h => own x (sub h))
      (fun ys h => rich ys (List.Subset.trans h sub)) (nd.filter _) (by omega)
    refine ⟨z,sub m,?_⟩
    intro K k
    rcases List.mem_cons.mp k with rfl|a
    · exact iff_of_false (by have := (List.mem_filter.mp m).2; simpa [f] using this) s
    · exact g K a
end

variable (M : Rank α) (slots : Mask α) (D : α → Mask α)

/-- Newest column first. A test sees slots and earlier columns only. -/
def Generic : List α → Prop
  | [] => True
  | z::zs => Generic zs ∧ ∀ H, Sub H (join slots (inside zs)) →
      (Closed M H z ↔ Spans M H (D z))

def Fits (D : α → Mask α) : List α → Mask α → Prop
  | [], _ => True
  | z::zs, H => ∃ x, D z x ∧ ¬ H x ∧ Fits D zs (add x H)

theorem inheritTests {zs ys : List α} (g : Generic M slots D zs) (sub : ys.Sublist zs) :
    Generic M slots D ys := by
  induction sub with
  | slnil => trivial
  | cons _ _ ih => exact ih g.1
  | cons_cons _ sub ih =>
    exact ⟨ih g.1,fun H h => g.2 H (fun i hi => (h i hi).imp_right (fun e => sub.subset e))⟩

theorem matchRank (free : ∀ H, Sub H slots → ∀ x, slots x → ¬ H x →
      M.r (add x H) = M.r H + 1)
    (allowed : ∀ z, Sub (D z) slots)
    (zs : List α) (g : Generic M slots D zs) (H : Mask α) (hs : Sub H slots) :
    M.r (join H (inside zs)) = M.r H + zs.length ↔ Fits D zs H := by
  induction zs generalizing H with
  | nil =>
    rw [show join H (inside []) = H by funext i; simp [join,inside]]
    exact iff_of_true (by simp) trivial
  | cons z zs ih =>
    let A := join H (inside zs)
    have eq : join H (inside (z::zs)) = add z A := by
      funext i; simp [A,inside,join,add,or_left_comm]
    have gen := g.2 A (fun i h => h.imp_left (hs i))
    have top : M.r A ≤ M.r H + zs.length := by
      have aux (ys : List α) : M.r (join H (inside ys)) ≤ M.r H + ys.length := by
        induction ys with
        | nil => rw [show join H (inside []) = H by funext i; simp [join,inside]]; simp
        | cons y ys h =>
          rw [show join H (inside (y::ys)) = add y (join H (inside ys)) by
            funext i; simp [inside,join,add,or_left_comm],List.length_cons]
          have := M.step y (join H (inside ys))
          omega
      exact aux zs
    have next (x) (dx : D z x) (hx : ¬ H x) :
        M.r (add x A) = M.r H + 1 + zs.length ↔ Fits D zs (add x H) := by
      have sx := allowed z x dx
      have h := ih g.1 (add x H) (by
        intro i hi
        exact hi.elim (fun e => e.symm ▸ sx) (hs i))
      rw [free H hs x sx hx, show join (add x H) (inside zs) = add x A by
        funext i; simp [A,join,add,or_assoc]] at h
      exact h
    rw [eq,List.length_cons]
    have := M.step z A
    constructor
    · intro e
      have escape : ∃ x, D z x ∧ ¬ Closed M A x := by
        apply Classical.byContradiction
        intro no
        have q := gen.mpr (fun x dx => Classical.byContradiction (fun n => no ⟨x,dx,n⟩))
        unfold Closed at q
        omega
      obtain ⟨x,dx,n⟩ := escape
      have hx : ¬ H x := by
        intro h
        apply n
        have same : add x A = A := by
          funext i
          exact propext ⟨fun a => a.elim (fun b => b.symm ▸ (show A x from .inl h)) id, Or.inr⟩
        unfold Closed; rw [same]
      have := M.step x A
      unfold Closed at n
      exact ⟨x,dx,hx,(next x dx hx).mp (by omega)⟩
    · rintro ⟨x,dx,hx,tail⟩
      have hit := (next x dx hx).mpr tail
      have := M.step x A
      have n : ¬ Closed M A z := fun e => by
        have q := gen.mp e x dx
        unfold Closed at q
        omega
      unfold Closed at n
      omega

private def tests : List α → List (Mask α)
  | [] => [fun _ => False]
  | x::xs => tests xs ++ (tests xs).map (add x)

private theorem size (xs : List α) : (tests xs).length = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [tests,ih,Nat.pow_succ,Nat.mul_two]

private theorem covers (xs : List α) (H : Mask α) (h : Sub H (inside xs)) :
    H ∈ tests xs := by
  induction xs generalizing H with
  | nil =>
    have e : H = fun _ => False := by
      funext i; exact propext ⟨fun hi => by simpa [inside] using h i hi,False.elim⟩
    rw [e]; simp [tests]
  | cons x xs ih =>
    rw [tests,List.mem_append]
    by_cases hx : H x
    · let K := fun i => H i ∧ i ≠ x
      have sub : Sub K (inside xs) := fun i hi =>
        (List.mem_cons.mp (h i hi.1)).resolve_left hi.2
      exact .inr (List.mem_map.mpr ⟨K,ih K sub,by
        funext i
        by_cases e : i = x
        · subst i; simp [add,hx]
        simp [add,e,K]⟩)
    exact .inl (ih H (fun i hi => (List.mem_cons.mp (h i hi)).resolve_left
      (fun eq => hx (eq ▸ hi))))

/-- One reserved list per applicant. All members have the same
allowed rows and any d of them span those rows. -/
def Pool (M : Rank α) (D : α → Mask α) (limit : Nat) (pool : List α) :=
  ∃ (A : Mask α) (d : Nat), pool.Nodup ∧ 2^limit * d < pool.length ∧
    (∀ z ∈ pool, D z = A ∧ Closed M A z) ∧
    ∀ ys : List α, ys ⊆ pool → ys.Nodup → ys.length = d → Spans M (inside ys) A

inductive Picks : List α → List (List α) → Prop
  | nil : Picks [] []
  | cons {z : α} {p zs ps} : z ∈ p → Picks zs ps → Picks (z::zs) (p::ps)

theorem Picks.length_eq {xs : List α} {ps} (h : Picks xs ps) : xs.length = ps.length := by
  induction h <;> simp_all

theorem realise (xs : List α) (full : ∀ i, i ∈ xs) (rows : List α)
    (ps : List (List α)) (limit : Nat) (bound : rows.length + ps.length ≤ limit)
    (pools : ∀ p ∈ ps, Pool M D limit p) :
    ∃ zs, Picks zs ps ∧ Generic M (inside rows) D zs := by
  induction ps with
  | nil => exact ⟨[],.nil,trivial⟩
  | cons p ps ih =>
    obtain ⟨zs,pick,g⟩ := ih (by simp at bound; omega) (fun q h => pools q (by simp [h]))
    obtain ⟨A,d,nd,many,own,rich⟩ := pools p (by simp)
    have len : (rows ++ zs).length ≤ limit := by
      rw [List.length_append,pick.length_eq]
      simp at bound; omega
    have small : (tests (rows ++ zs)).length * d < p.length := by
      rw [size]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right d
        (Nat.pow_le_pow_right (by decide) len)) many
    obtain ⟨z,mem,h⟩ := choose M xs full _ p A d (fun y hy => (own y hy).2) rich nd small
    refine ⟨z::zs,.cons mem pick,g,?_⟩
    intro H sub
    rw [(own z mem).1]
    exact h H (covers _ H (fun i hi => List.mem_append.mpr (sub i hi)))

/-- A full projected square witnesses spanning before the contraction.
A is the allowed set, C the complementary rows, Y the chosen columns. -/
theorem projected (xs : List α) (full : ∀ i, i ∈ xs) (A C Y : Mask α)
    (fullRank : inc M C Y = M.r A) (support : Spans M A Y) :
    Spans M Y A := by
  have u := falling M xs full (A := fun _ => False) (B := C) (fun _ h => False.elim h) Y
  have e : join (fun _ => False) Y = Y := by funext i; simp [join]
  unfold inc at u
  rw [e,M.zero] at u
  have lo : M.r A ≤ M.r Y := by unfold inc at fullRank; omega
  have eq := absorb M xs full support
  intro x hx
  have := HalfGraph.mono M xs full (X := add x Y) (Y := join A Y)
    (fun i h => h.elim (fun a => .inl (a.symm ▸ hx)) Or.inr)
  have := M.step x Y
  unfold Closed
  omega
end LinearMatroid.SlotColumns
