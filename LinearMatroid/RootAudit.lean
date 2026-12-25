import LinearMatroid.RunFrontier
import LinearMatroid.FlushFrontier

namespace LinearMatroid.RootAudit

/-- One live incidence. d bounds the bottleneck from its origin to the
current vertex. All three fields are proof data, measured in ranks. -/
structure Item where
  w : Nat
  h : Nat
  d : Nat

def loss (t : Nat) (x : Item) : Nat :=
  if t ≤ x.h ∧ x.w < max t x.d then 1 else 0

def count (t : Nat) (xs : List Item) := (xs.map (loss t)).sum

def raiseTo (h : Nat) (x : Item) : Item := {x with h := h}
def move (h : Nat) (x : Item) : Item := {x with d := max x.d h}

def Valid (xs : List Item) := ∀ x ∈ xs, x.w ≤ x.h ∧ x.d ≤ x.h

/-- Unchanged items may be left at the end. Each pair has its lower
packet listed explicitly. The upper packet can be included in the
unchanged part. lo is a lower bound on all remaining packet maxima. -/
inductive Pass (b : Nat) : Nat → List Item → List Item → Prop
| done {lo xs} : Pass b lo xs xs
| pair {lo a h xs ys zs} (order : lo ≤ a ∧ a ≤ h)
    (small : xs.length ≤ b) (same : ∀ x ∈ xs, x.h = a)
    (rest : Pass b h ys zs) :
    Pass b lo (xs ++ ys) (xs.map (raiseTo h) ++ zs)

theorem pass {b lo xs ys} (p : Pass b lo xs ys) (t : Nat) :
    count t ys ≤ count t xs + (if lo < t then b else 0) ∧
    (Valid xs → Valid ys) := by
  induction p with
  | done => exact ⟨Nat.le_add_right .., id⟩
  | @pair lo a h xs ys zs order small same rest ih =>
    have localBound : count t (xs.map (raiseTo h)) ≤
        count t xs + (if a < t ∧ t ≤ h then xs.length else 0) := by
      clear small
      induction xs with
      | nil => simp [count]
      | cons x xs step =>
        have hx := same x (by simp)
        specialize step (fun y hy => same y (by simp [hy]))
        simp only [count, List.map_cons, List.sum_cons, List.length_cons] at *
        unfold loss raiseTo at *
        grind
    constructor
    · have e := ih.1
      simp only [count, List.map_append, List.sum_append] at *
      grind
    · intro ok
      unfold Valid at *
      simp only [List.mem_append, List.mem_map] at *
      have tail := ih.2 (fun x hx => ok x (.inr hx))
      intro x hx
      rcases hx with ⟨y,hy,rfl⟩ | hx
      · have := ok y (.inl hy)
        have := same y hy
        unfold raiseTo; dsimp
        omega
      · exact tail x hx

/-- A take moves the root by bottleneck at most h. A stale take
may use the very same upper bound. -/
theorem take {h : Nat} {xs : List Item} (least : ∀ x ∈ xs, h ≤ x.h) (t : Nat) :
    count t (xs.map (move h)) = count (max t h) xs ∧
    (Valid xs → Valid (xs.map (move h))) := by
  constructor
  · induction xs with
    | nil => rfl
    | cons x xs ih =>
      have := least x (by simp)
      specialize ih (fun y hy => least y (by simp [hy]))
      have e : loss t (move h x) = loss (max t h) x := by
        unfold loss move
        grind
      simp only [count, List.map_cons, List.sum_cons, e] at *
      omega
  · intro ok y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have := least x hx
    have := ok x hx
    unfold move; dsimp
    omega

private theorem permSum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons | swap | trans => (try simp only [List.sum_cons] at *) <;> omega

inductive Paths : List Item → List Nat → Prop
| nil : Paths [] []
| cons {x : Item} {d xs ds} (ok : d ≤ x.d) (tail : Paths xs ds) :
    Paths (x::xs) (d::ds)

inductive Search : Nat → List Item → Prop
| start : Search 0 []
| expose {k xs} (prev : Search k xs) (w : Nat) : Search k (⟨w,w,0⟩ :: xs)
| reorder {k xs ys} (prev : Search k xs) (perm : xs.Perm ys) : Search k ys
| flush {k xs ys b} (prev : Search k xs) (p : Pass b 0 xs ys) : Search (k+b) ys
| pop {k x xs} (prev : Search k (x::xs)) (least : ∀ y ∈ xs, x.h ≤ y.h) :
    Search k (xs.map (move x.h))

theorem invariant {k xs} (s : Search k xs) :
    Valid xs ∧ ∀ t, count t xs ≤ k := by
  induction s with
  | start => simp [Valid, count]
  | expose prev w ih =>
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · simp
      · exact ih.1 x h
    · intro t
      have z : loss t ⟨w,w,0⟩ = 0 := by unfold loss; grind
      simpa [count, z] using ih.2 t
  | reorder prev perm ih =>
    refine ⟨fun x hx => ih.1 x (perm.mem_iff.mpr hx), fun t => ?_⟩
    unfold count
    rw [← permSum (perm.map (loss t))]
    exact ih.2 t
  | flush prev p ih =>
    refine ⟨(pass p 0).2 ih.1, fun t => ?_⟩
    have := (pass p t).1
    have := ih.2 t
    split at * <;> omega
  | @pop k x xs prev least ih =>
    refine ⟨(take least 0).2 (fun y hy => ih.1 y (by simp [hy])), fun t => ?_⟩
    rw [(take least t).1]
    have := ih.2 (max t x.h)
    simp only [count, List.map_cons, List.sum_cons] at *
    omega

/-- A terminal check can use any tighter bottleneck estimate, including
a local MST path. Ignore stale items by giving them estimate zero. -/
theorem audit {k xs scale n work} (s : Search k xs)
    (budget : FlushFrontier.Budget scale 0 n work k)
    (ds : List Nat) (paths : Paths xs ds) :
    scale * ((xs.zip ds).filter fun p => p.1.w < p.2).length ≤ n ∧
    work ≤ scale * 16 * n := by
  have bound := (invariant s).2 0
  have sub : ((xs.zip ds).filter fun p => p.1.w < p.2).length ≤ count 0 xs := by
    clear bound s
    induction paths with
    | nil => simp [count]
    | cons h _ ih =>
      simp only [List.zip_cons_cons, List.filter_cons, count, List.map_cons, List.sum_cons] at *
      unfold loss at *
      split <;> (try simp only [List.length_cons]) <;> grind
  obtain ⟨a,b⟩ := FlushFrontier.total budget
  exact ⟨Nat.le_trans (Nat.mul_le_mul_left scale (Nat.le_trans sub bound)) a, b⟩

end LinearMatroid.RootAudit

namespace LinearMatroid.RootAudit

/-- A winning cut for a noninternal edge descends by colouring the
whole piece like the root. 'early' ranges over retained noninternal
edges no heavier than the candidate, oriented with y outside. The
local forest links at this threshold are all strictly cheaper. -/
theorem rootCut {V : Type} (root : V) (piece cut : V → Bool)
    (early link : V → V → Prop)
    (cheap : ∀ x y, link x y → cut x = cut y)
    (orient : ∀ x y, early x y → piece y = false)
    (reach : ∀ x y, early x y → piece x = true →
      RunFrontier.Light link x root) :
    ∃ c : V → Bool, (∀ x, piece x = true → c x = cut root) ∧
      ∀ x y, early x y → c x = cut x ∧ c y = cut y := by
  refine ⟨fun x => if piece x then cut root else cut x, ?_, ?_⟩
  · intro x hx
    simp [hx]
  · intro x y h
    cases e : piece x with
    | false => simp [e, orient x y h]
    | true => simp [e, orient x y h, RunFrontier.sameSide cut cheap (reach x y h e)]

end LinearMatroid.RootAudit
