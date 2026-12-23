import Std

namespace LinearMatroid.Shy.Packets

/-- At a fixed threshold, count cheap arrivals and cheap representatives.
Deletions may outnumber arrivals, in either trace. -/
structure Bin where
  cheap : Nat
  reps : Nat
  pops : Nat
  covered : 12 * reps ≤ cheap

structure State where
  full : Nat
  small : Nat
  debt : Nat

def Valid (s : State) := 12*s.small ≤ s.full + s.debt ∧ s.debt < 12

def step (s : State) (b : Bin) : State :=
  ⟨s.full + b.cheap - b.pops, s.small + b.reps - (s.debt + b.pops)/12,
   (s.debt + b.pops)%12⟩

theorem step_valid {s : State} (v : Valid s) (b : Bin) : Valid (step s b) := by
  have := b.covered
  unfold Valid at *
  simp only [step]
  omega

theorem scan_valid {s : State} (v : Valid s) (bs : List Bin) :
    Valid (bs.foldl step s) := by
  induction bs generalizing s with
  | nil => exact v
  | cons b bs ih => exact ih (step_valid v b)

def Alive (get : State → Nat) : State → List Bin → Prop
  | _, [] => True
  | s, b :: bs => 0 < get (step s b) ∧ Alive get (step s b) bs

theorem lift {s : State} (v : Valid s) {bs : List Bin}
    (h : Alive State.small s bs) : Alive State.full s bs := by
  induction bs generalizing s with
  | nil => trivial
  | cons b bs ih =>
    rw [Alive] at h ⊢
    have w := step_valid v b
    refine ⟨?_, ih w h.2⟩
    have := h.1
    unfold Valid at w
    omega

/-- Total counters at the top threshold, including ignored empty pops. -/
theorem mass (s : State) (bs : List Bin) :
    12*s.small + 12*(bs.map Bin.reps).sum + (bs.foldl step s).debt ≤
    12*(bs.foldl step s).small + (bs.map Bin.pops).sum + s.debt := by
  induction bs generalizing s with
  | nil => simp
  | cons b bs ih =>
    specialize ih (step s b)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have aux : 12*s.small + 12*b.reps + (step s b).debt ≤
        12*(step s b).small + b.pops + s.debt := by
      simp only [step]
      omega
    omega

theorem shrink {n h m d z : Nat} (big : 512 < n)
    (bins : h ≤ (n+511)/512 + 1) (packets : n ≤ 16*m + 15*h)
    (oriented : 2*d ≤ n) (survive : 12*m ≤ 12*z + d)
    (fits : 5*z ≤ n) : 64*(m + (n-5*z)) ≤ 63*n := by
  have : 512*h ≤ 3*n := by omega
  omega

end LinearMatroid.Shy.Packets
