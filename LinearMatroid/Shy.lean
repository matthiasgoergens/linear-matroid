import Std

/-!
Threshold semantics for the elementary offline heap algorithm.
At a fixed threshold, a queue is summarised by the number of live keys
at most that threshold. For an occurrence with that key, survival means
the count stays positive after the occurrence enters.
-/
namespace LinearMatroid.Shy

structure Op where
  cheap : Bool
  grow : Bool

def Op.run (x : Op) (q : Nat) : Nat :=
  q + (if x.cheap then 1 else 0) - (if x.grow then 0 else 1)

/-- Computed starting from empty: #pops of a key above the threshold,
then the final number of keys at most the threshold. -/
structure Summary where
  highPops : Nat
  lowKept : Nat

def Summary.step (s : Summary) (x : Op) : Summary :=
  let arrival := s.lowKept + if x.cheap then 1 else 0
  ⟨s.highPops + (if !x.grow && arrival == 0 then 1 else 0), x.run s.lowKept⟩

def Summary.eval (s : Summary) (q : Nat) := q - s.highPops + s.lowKept

theorem step_eval (s : Summary) (x : Op) (q : Nat) :
    (s.step x).eval q = x.run (s.eval q) := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> simp [Summary.eval, Summary.step, Op.run] <;>
    first | omega | (split <;> omega)

def run (q : Nat) (x : Op) := x.run q

theorem block_eval (ops : List Op) (s : Summary) (q : Nat) :
    (ops.foldl Summary.step s).eval q = ops.foldl run (s.eval q) := by
  induction ops generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, step_eval, run]

/-- The block's effect is a truncated subtraction followed by addition. -/
theorem from_empty (ops : List Op) (q : Nat) :
    let s := ops.foldl Summary.step ⟨0,0⟩
    ops.foldl run q = q - s.highPops + s.lowKept := by
  simpa [Summary.eval] using (block_eval ops ⟨0,0⟩ q).symm

/-- A D phase inserts its entire group, then deletes its size.
An F phase only inserts. Their parameters depend on the threshold. -/
inductive Phase where
  | drop (above : Nat)
  | push (belowOrEqual : Nat)

def Phase.run : Phase → Nat → Nat
  | .drop a, q => q - a
  | .push f, q => q + f

/-- Original counts are measured at a lifted key, compressed counts
at a no-larger representative. -/
inductive Bounds : Phase → Phase → Prop where
  | drop {a c} : a ≤ 4*c → Bounds (.drop a) (.drop c)
  | push {f d} : 4*d ≤ f → Bounds (.push f) (.push d)

/-- The two rounding directions for a single threshold. -/
theorem rounded (a f : Nat) :
    Bounds (.drop a) (.drop ((a+3)/4)) ∧ Bounds (.push f) (.push (f/4)) :=
  ⟨.drop (by omega), .push (by omega)⟩

theorem scaled_step {p s : Phase} {q c : Nat} (h : Bounds p s) (hq : 4*c ≤ q) :
    4 * s.run c ≤ p.run q := by
  cases h <;> simp [Phase.run] <;> omega

inductive Aligned : List Phase → List Phase → Prop where
  | nil : Aligned [] []
  | cons {p s ps ss} : Bounds p s → Aligned ps ss → Aligned (p :: ps) (s :: ss)

def scan (q : Nat) (ps : List Phase) :=
  ps.foldl (fun n p => p.run n) q

theorem scaled_scan {ps ss : List Phase} (rel : Aligned ps ss)
    {q c : Nat} (hq : 4*c ≤ q) : 4 * scan c ss ≤ scan q ps := by
  induction rel generalizing q c with
  | nil => exact hq
  | cons h _ ih => exact ih (scaled_step h hq)

/-- Start immediately before the key's own insertion phase. The count
must stay positive at every phase end, including the first one. -/
def Alive : Nat → List Phase → Prop
  | _, [] => True
  | q, p :: ps => 0 < p.run q ∧ Alive (p.run q) ps

theorem scaled_alive {ps ss : List Phase} (rel : Aligned ps ss)
    {q c : Nat} (hq : 4*c ≤ q) (kept : Alive c ss) : Alive q ps := by
  induction rel generalizing q c with
  | nil => trivial
  | cons h _ ih =>
    rw [Alive] at kept ⊢
    have he := scaled_step h hq
    exact ⟨by have := kept.1; omega, ih he kept.2⟩

/-- Split each trace at the start of the group containing the two keys. -/
theorem lift_survivor {pre post smallPre smallPost : List Phase}
    (hp : Aligned pre smallPre)
    (hs : Aligned post smallPost)
    (kept : Alive (scan 0 smallPre) smallPost) :
    Alive (scan 0 pre) post :=
  scaled_alive hs (scaled_scan hp (by decide : 4*0 ≤ 0)) kept

end LinearMatroid.Shy

namespace LinearMatroid.Shy

/-- For the phase in which a distinguished key x occurs, the strict
threshold counts one more D item as above, or one fewer F item as cheap. -/
def Phase.strict : Phase → Phase
  | .drop a => .drop (a+1)
  | .push f => .push (f-1)

def ContainsKey : Phase → Prop
  | .drop _ => True
  | .push f => 0 < f

theorem gap_step (p : Phase) (q : Nat) :
    p.run (q+1) = p.run q ∨ p.run (q+1) = p.run q + 1 := by
  cases p <;> simp [Phase.run] <;> omega

theorem scan_gap (ps : List Phase) (q : Nat) :
    scan q ps < scan (q+1) ps ↔ Alive (q+1) ps := by
  induction ps generalizing q with
  | nil => simp [scan, Alive]
  | cons p ps ih =>
    change scan (p.run q) ps < scan (p.run (q+1)) ps ↔ _
    rw [Alive]
    rcases gap_step p q with e | e
    · have hz : p.run (q+1) = 0 := by
        cases p <;> simp [Phase.run] at * <;> omega
      simp [e, show p.run q = 0 by omega]
    · rw [e, ih]
      simp

/-- A final gap between counts at <x and ≤x says exactly that x
survived. No later phase contains the distinguished occurrence again. -/
theorem gap_iff_alive (p : Phase) (hp : ContainsKey p) (ps : List Phase) (q : Nat) :
    scan (p.strict.run q) ps < scan (p.run q) ps ↔ Alive q (p :: ps) := by
  have cases' : (p.run q = 0 ∧ p.strict.run q = 0) ∨
      p.run q = p.strict.run q + 1 := by
    cases p <;> simp [ContainsKey, Phase.strict, Phase.run] at * <;> omega
  rw [Alive]
  rcases cases' with ⟨a,b⟩ | e
  · simp [a,b]
  · rw [e, scan_gap]
    simp

/-- Lift in the final threshold-count semantics. Earlier and later
phases need only respect the scaled inequalities for this pair of keys. -/
theorem gap_lift {pre post smallPre smallPost : List Phase}
    {p s : Phase} (hp : Aligned pre smallPre)
    (hs : Aligned post smallPost) (here : Bounds p s)
    (big : ContainsKey p) (small : ContainsKey s)
    (kept : scan (s.strict.run (scan 0 smallPre)) smallPost <
            scan (s.run (scan 0 smallPre)) smallPost) :
    scan (p.strict.run (scan 0 pre)) post < scan (p.run (scan 0 pre)) post := by
  rw [gap_iff_alive p big]
  rw [gap_iff_alive s small] at kept
  exact lift_survivor hp (.cons here hs) kept

end LinearMatroid.Shy
