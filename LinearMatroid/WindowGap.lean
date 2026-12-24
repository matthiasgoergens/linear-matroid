import Std

/-! Parallel pairs in a hierarchy of chains. A slot records the number
of a window and its side. Only necessary order constraints are imposed. -/
namespace LinearMatroid.WindowGap

structure Slot where
  time : Nat
  side : Bool

def prior (x y : Slot) := x.time ≤ y.time ∧ (x.time = y.time → x.side = y.side)

structure Pair where
  x : Slot
  y : Slot

def hit (p : Pair) := p.x.time = p.y.time ∧ p.x.side ≠ p.y.side

open Classical
noncomputable def score (ps : List Pair) := (ps.filter (fun p => decide (hit p))).length

theorem zero (ps : List Pair) (h : ∀ p ∈ ps, ¬ hit p) : score ps = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := h p (by simp)
    have t := ih (by intro q m; exact h q (by simp [m]))
    simp [score,hp] at t ⊢
    exact t

abbrev Row := List Pair × List Pair

def earlier (a b : Row) :=
  ∀ p ∈ a.1, ∀ q ∈ b.1, prior q.y p.y ∧
    ∀ z ∈ a.2, prior p.x z.x ∧ prior p.x z.y ∧ prior z.x q.x ∧ prior z.y q.x

def active (a : Row) := ∃ p ∈ a.1, hit p

theorem trapped {a b : Row} (e : earlier a b) (l : active a) (r : active b) :
    score a.2 = 0 := by
  obtain ⟨p,m,h⟩ := l
  obtain ⟨q,n,k⟩ := r
  obtain ⟨back,f⟩ := e p m q n
  apply zero
  intro z hz
  obtain ⟨u,v,w,t⟩ := f z hz
  have a₁ := h.1
  have a₂ := k.1
  have a₃ := back.1
  have a₄ := u.1
  have a₅ := v.1
  have a₆ := w.1
  have a₇ := t.1
  exact fun bad => bad.2 ((u.2 (by omega)).symm.trans (v.2 (by omega)))

def flatten (rs : List Row) := rs.flatMap (fun r => r.1 ++ r.2)

def valid (b : Nat) : Nat → List Pair → Prop
  | 0, ps => ps.length = b
  | h+1, ps => ∃ rs : List Row, ps = flatten rs ∧ rs.length = b ∧
    rs.Pairwise earlier ∧ ∀ a ∈ rs, a.1.length = b^(h+1) ∧ valid b h a.2

theorem rows (rs : List Row) (w cap : Nat) (small : w ≤ cap)
    (order : rs.Pairwise earlier)
    (bounds : ∀ a ∈ rs, a.1.length = w ∧ score a.2 ≤ cap) :
    score (flatten rs) ≤ rs.length * cap + (if ∃ a ∈ rs, active a then w else 0) := by
  induction rs with
  | nil => simp [flatten,score]
  | cons a rs ih =>
    obtain ⟨sep,ord⟩ := List.pairwise_cons.mp order
    obtain ⟨len,c⟩ := bounds a (by simp)
    have t := ih ord (fun r m => bounds r (by simp [m]))
    have s : score a.1 ≤ w := len ▸ List.length_filter_le _ _
    rw [show flatten (a::rs) = (a.1 ++ a.2) ++ flatten rs by simp [flatten],
      List.length_cons,Nat.succ_mul]
    have add (x y : List Pair) : score (x ++ y) = score x + score y := by
      simp [score]
    rw [add,add]
    simp only [List.mem_cons,exists_eq_or_imp]
    by_cases ha : active a
    · by_cases hr : ∃ r ∈ rs, active r
      · obtain ⟨r,m,h⟩ := hr
        have := trapped (sep r m) ha h
        split at t <;> split <;> first | omega | grind
      · simp [ha,hr] at t ⊢
        omega
    · have z := zero a.1 (fun p m h => ha ⟨p,m,h⟩)
      simp only [ha,false_or,z,Nat.zero_add]
      omega

theorem gap (b h : Nat) (ps : List Pair) (ok : valid b h ps) :
    ps.length = (h+1)*b^(h+1) ∧ score ps ≤ (b+h)*b^h := by
  induction h generalizing ps with
  | zero =>
    change ps.length = b at ok
    have e : score ps ≤ ps.length := List.length_filter_le _ _
    simp [ok] at e ⊢
    exact e
  | succ h ih =>
    obtain ⟨rs,rfl,len,ord,f⟩ := ok
    have size (xs : List Row) (sub : ∀ a ∈ xs, a ∈ rs) :
        (flatten xs).length = xs.length * ((h+2)*b^(h+1)) := by
      induction xs with
      | nil => simp [flatten]
      | cons a xs tail =>
        obtain ⟨l,v⟩ := f a (sub a (by simp))
        have t := tail (fun r m => sub r (by simp [m]))
        rw [show flatten (a::xs) = (a.1 ++ a.2) ++ flatten xs by simp [flatten],
          List.length_append,List.length_append,l,(ih a.2 v).1,t,List.length_cons,
          Nat.succ_mul xs.length,Nat.succ_mul (h+1)]
        omega
    constructor
    · rw [size rs (fun _ m => m),len,Nat.mul_comm b,Nat.mul_assoc,← Nat.pow_succ]
    · have bound := rows rs (b^(h+1)) ((b+h)*b^h)
        (by rw [Nat.pow_succ,Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega))
        ord (fun a m => ⟨(f a m).1,(ih a.2 (f a m).2).2⟩)
      rw [len,Nat.mul_comm b,Nat.mul_assoc,← Nat.pow_succ] at bound
      rw [← Nat.add_assoc,Nat.succ_mul]
      simp only [Nat.succ_eq_add_one] at bound ⊢
      split at bound <;> omega

end LinearMatroid.WindowGap
