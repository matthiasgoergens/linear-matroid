import Std

/-! Double-ended path interpolation at one key threshold. Only the number
of incoming keys below the threshold varies. A common operation may add
a whole bag, delete either extreme in bulk, or record decisions made in
a detached branch. Excess pop requests do nothing. -/
namespace LinearMatroid.TwoEndpoints

structure Counts where
  size : Nat
  rejected : Nat
  live : Nat
  accepted : Nat
  deriving Repr, DecidableEq

def total (x : Counts) := x.rejected + x.live + x.accepted

inductive Op where
  | add (n cheap : Nat)
  | reject (k : Nat)
  | accept (k : Nat)
  | detached (cheapRejected cheapAccepted : Nat)

/-- At a maximum pop all expensive keys go first. The cheap keys that
remain occupy at most the new live size. -/
def step (x : Counts) : Op → Counts
  | .add n c => {x with size := x.size + n, live := x.live + c}
  | .reject k => {x with size := x.size - k, live := x.live - k, rejected := x.rejected + min k x.live}
  | .accept k => {x with size := x.size - k, live := min x.live (x.size - k), accepted := x.accepted + (x.live - (x.size - k))}
  | .detached r a => {x with rejected := x.rejected + r, accepted := x.accepted + a}

def run (s q : Nat) (ops : List Op) : Counts := ops.foldl step ⟨s,0,q,0⟩

/-- All increases from the left endpoint to the middle run precede
all increases from the middle to the right endpoint, in the order
rejected, live, accepted. This includes the degenerate case with no
increase in live count over the entire input interval. -/
structure Ordered (x y z : Counts) : Prop where
  size₁ : x.size = y.size
  size₂ : y.size = z.size
  r₁ : x.rejected ≤ y.rejected
  r₂ : y.rejected ≤ z.rejected
  h₁ : x.live ≤ y.live
  h₂ : y.live ≤ z.live
  a₁ : x.accepted ≤ y.accepted
  a₂ : y.accepted ≤ z.accepted
  low : y.rejected < z.rejected → x.live = y.live ∧ x.accepted = y.accepted
  high : x.accepted < y.accepted → y.live = z.live ∧ y.rejected = z.rejected

theorem Ordered.step {x y z : Counts} (h : Ordered x y z) (op : Op) :
    Ordered (TwoEndpoints.step x op) (TwoEndpoints.step y op) (TwoEndpoints.step z op) := by
  obtain ⟨s,t,r,u,f,g,a,b,l,k⟩ := h
  cases op <;> constructor <;> simp only [TwoEndpoints.step] <;> omega

theorem step_total {x y : Counts} (op : Op) (q : Nat) (h : total y = total x + q) :
    total (step y op) = total (step x op) + q := by
  cases op <;> simp only [total,step] at * <;> omega

theorem ordered (ops : List Op) {s q : Nat} (hq : q ≤ s) :
    Ordered (run s 0 ops) (run s q ops) (run s s ops) ∧
    total (run s q ops) = total (run s 0 ops) + q ∧
    total (run s s ops) = total (run s 0 ops) + s := by
  rw [← List.reverse_reverse ops]
  generalize ops.reverse = l
  induction l with
  | nil =>
    simp only [List.reverse_nil,run,List.foldl_nil]
    refine ⟨?_,rfl,rfl⟩
    constructor <;> simp [hq]
  | cons op l ih =>
    rw [List.reverse_cons]
    simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil] at ih ⊢
    exact ⟨ih.1.step op,step_total op q ih.2.1,step_total op s ih.2.2⟩

/-- Reconstruct the result at q from the runs at 0 and s. -/
def interpolate (s q : Nat) (x z : Counts) : Counts :=
  let r := x.rejected + min q (z.rejected - x.rejected)
  let a := x.accepted + (q + (z.accepted - x.accepted) - s)
  ⟨x.size,r,total x + q - r - a,a⟩

theorem interpolation (ops : List Op) {s q : Nat} (hq : q ≤ s) :
    run s q ops = interpolate s q (run s 0 ops) (run s s ops) := by
  have aux {x y z : Counts} (h : Ordered x y z)
      (p : total y = total x + q) (t : total z = total x + s) :
      y = interpolate s q x z := by
    obtain ⟨d,e,r,u,f,g,a,b,l,k⟩ := h
    cases y
    simp only [interpolate,total,Counts.mk.injEq] at *
    omega
  obtain ⟨h,p,t⟩ := ordered ops hq
  exact aux h p t

/-- Equality of the two extreme runs implies equality for every
incoming multiset of the same size at the given threshold. -/
theorem endpoints {s q : Nat} (hq : q ≤ s) {p p' : List Op}
    (hi : run s 0 p = run s 0 p') (lo : run s s p = run s s p') :
    run s q p = run s q p' := by
  rw [interpolation p hq, interpolation p' hq,hi,lo]

/-- The six-batch path summary at a threshold. X, Y, Z and F are group
sizes. Lowercase fields count cheap elements in those groups. R and A
are the cheap detached decisions. -/
structure Summary where
  f : Nat
  g : Nat
  X : Nat
  Y : Nat
  Z : Nat
  F : Nat
  x : Nat
  y : Nat
  z : Nat
  h : Nat
  R : Nat
  A : Nat

structure Fits (s : Nat) (u : Summary) : Prop where
  roomX : u.f + u.g + u.Z + u.X ≤ s
  roomY : u.f + u.g + u.Z + u.Y ≤ s
  withinX : u.x ≤ u.X
  withinY : u.y ≤ u.Y
  withinZ : u.z ≤ u.Z
  withinF : u.h ≤ u.F
  ordered : u.y = 0 ∨ u.x = u.X

def schedule (u : Summary) : List Op :=
  [.reject u.f, .accept u.g,
   .add u.Z u.z, .reject u.Z, .accept u.Z,
   .add (u.X + u.Y) (u.x + u.y), .reject u.X, .accept u.Y,
   .add u.F u.h, .detached u.R u.A]

def high (s : Nat) (u : Summary) : Counts :=
  ⟨s - (u.f + u.g + u.Z) + u.F, u.R + u.x + u.z, u.h + u.y, u.A⟩

def low (s : Nat) (u : Summary) : Counts :=
  ⟨s - (u.f + u.g + u.Z) + u.F, u.R + u.f + u.X + u.Z,
    u.h + u.x + (s - (u.f + u.g + u.Z + u.X)), u.A + u.g + u.y + u.z⟩

theorem schedule_high {s : Nat} {u : Summary} (ok : Fits s u) :
    run s 0 (schedule u) = high s u := by
  obtain ⟨i,j,x,y,z,h,e⟩ := ok
  simp only [run,schedule,List.foldl_cons,List.foldl_nil,step,high,Counts.mk.injEq]
  omega

theorem schedule_low {s : Nat} {u : Summary} (ok : Fits s u) :
    run s s (schedule u) = low s u := by
  obtain ⟨i,j,x,y,z,h,e⟩ := ok
  simp only [run,schedule,List.foldl_cons,List.foldl_nil,step,low,Counts.mk.injEq]
  omega

theorem replace {s q : Nat} {ops : List Op} {u : Summary} (hq : q ≤ s) (ok : Fits s u)
    (hi : run s 0 ops = high s u) (lo : run s s ops = low s u) :
    run s q ops = run s q (schedule u) :=
  endpoints hq (hi.trans (schedule_high ok).symm) (lo.trans (schedule_low ok).symm)

end LinearMatroid.TwoEndpoints
