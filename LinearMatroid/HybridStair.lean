import Std

/-! A staircase with m intact pairs and u single labels. The potential
is a sum of truncated linear functions at dyadic scales. -/
namespace LinearMatroid.HybridStair

/-- Reflected fair walk, four equally likely branches per pair. -/
def walk : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | m+1, f => walk m (fun x => f (x-1) + 2*f x + f (x+1))

theorem mono {f g : Nat → Nat} (m : Nat) (h : ∀ x, f x ≤ g x) :
    walk m f ≤ walk m g := by
  induction m generalizing f g with
  | zero => exact h 0
  | succ m ih =>
    rw [walk,walk]
    apply ih; intro x
    have := h (x-1); have := h x; have := h (x+1); omega

theorem linear (m c : Nat) (f g : Nat → Nat) :
    walk m (fun x => c*f x + g x) = c*walk m f + walk m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    rw [walk,walk,walk,←ih]
    congr 1
    funext x
    simp only [Nat.mul_add,Nat.mul_left_comm 2 c]
    omega

theorem const (m c : Nat) : walk m (fun _ => c) = 4^m*c := by
  induction m generalizing c with
  | zero => simp [walk]
  | succ m ih =>
    rw [walk,ih,Nat.pow_succ,Nat.mul_assoc,show c+2*c+c=4*c by omega]

theorem square (m : Nat) : walk m (fun x => x*x) ≤ m*4^m := by
  induction m with
  | zero => simp [walk]
  | succ m ih =>
    rw [walk]
    refine Nat.le_trans (mono (g:=fun x => 4*(x*x)+4) m ?_) ?_
    · intro x
      cases x with
      | zero => decide
      | succ x => simp only [Nat.succ_sub_one,Nat.succ_mul,Nat.mul_succ]; omega
    · rw [linear m 4 (fun x => x*x) (fun _ => 4),const,Nat.succ_mul m,Nat.pow_succ,
        ←Nat.mul_assoc m]
      omega

theorem young (x t : Nat) : 2*t*x ≤ x*x+t*t := by
  rcases Nat.le_total x t with h|h
  · have a := Nat.mul_le_mul_left (t-x) h
    rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm t x] at a
    have b := Nat.mul_le_mul_left x h
    have c := Nat.mul_le_mul_right t h
    rw [Nat.mul_assoc,Nat.mul_comm t x]; omega
  · have a := Nat.mul_le_mul_left (x-t) h
    rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm t x] at a
    have b := Nat.mul_le_mul_left t h
    have c := Nat.mul_le_mul_right x h
    rw [Nat.mul_comm t x] at b c
    rw [Nat.mul_assoc,Nat.mul_comm t x]; omega

theorem scaled_mean (m t : Nat) (fit : t*t ≤ m) :
    t * walk m id ≤ m*4^m := by
  have h := mono (f:=fun x => 2*t*id x+0) (g:=fun x => 1*(x*x)+t*t) m
    (fun x => by simpa using young x t)
  rw [linear m _ id (fun _ => 0),const,linear m 1 (fun x => x*x) (fun _ => t*t),
     const,Nat.mul_assoc 2,Nat.mul_zero,Nat.one_mul,Nat.mul_comm (4^m)] at h
  have := square m
  have := Nat.mul_le_mul_right (4^m) fit
  omega

def term (j m u : Nat) := m - (2^j*u + 2^j*2^j)
def phi : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k+1, m, u => phi k m u + term k m u

theorem initial (k m : Nat) (big : 2^k*2^k ≤ m) :
    k*m ≤ 2*phi k m 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc,Nat.mul_left_comm (2^k) 2] at big
    specialize ih (by omega)
    rw [Nat.succ_mul,phi,term,Nat.mul_zero]
    omega

theorem one {m u a b v w d : Nat} (lost : m ≤ a+b+d)
    (single : v+w ≤ u+2*d) (j : Nat) :
    term j m u ≤ term j a v + term j b w + 2^j*2^j + 3*(2^j*d) := by
  have h := Nat.mul_le_mul_left (2^j) single
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (2^j) 2] at h
  have c := Nat.mul_le_mul_right d (Nat.two_pow_pos j)
  unfold term
  omega

theorem geom {m u a b v w d : Nat} (lost : m ≤ a+b+d)
    (single : v+w ≤ u+2*d) (j : Nat) :
    phi (j+1) m u ≤ phi (j+1) a v + phi (j+1) b w +
      2*(2^j*2^j) + 6*(2^j*d) := by
  induction j with
  | zero =>
    have h := one lost single 0
    simp only [phi,Nat.pow_zero] at *
    omega
  | succ j ih =>
    have h := one lost single (j+1)
    simp only [phi.eq_2] at ih ⊢
    rw [Nat.pow_succ,Nat.mul_comm (2^j) 2,Nat.mul_assoc,Nat.mul_left_comm (2^j) 2,
        Nat.mul_assoc 2 (2^j) d] at h ⊢
    omega

/-- A common multiplier t for all outcomes at a given parent.
Use the last nonzero dyadic scale, or zero for an empty potential. -/
theorem multiplier (k m u : Nat) :
    ∃ t, t*t ≤ m ∧ t*u ≤ m ∧ ∀ a b v w d : Nat, m ≤ a+b+d →
      v+w ≤ u+2*d → phi k m u ≤ phi k a v + phi k b w + 2*m + 6*(t*d) := by
  induction k with
  | zero => exact ⟨0,by simp [phi]⟩
  | succ k ih =>
    by_cases h : 2^k*u + 2^k*2^k < m
    · refine ⟨2^k,by omega,by omega,fun a b v w d l s => ?_⟩
      have := geom l s k
      omega
    obtain ⟨t,x,y,r⟩ := ih
    refine ⟨t,x,y,fun a b v w d l s => ?_⟩
    have := r a b v w d l s
    rw [phi,phi,phi]; unfold term at *
    omega

structure Outcome where
  a : Nat
  v : Nat
  b : Nat
  w : Nat
  d : Nat

def children (k : Nat) (o : Outcome) := phi k o.a o.v + phi k o.b o.w

def valid (m u : Nat) (o : Outcome) :=
  m ≤ o.a+o.b+o.d ∧ o.v+o.w ≤ u+2*o.d

/-- Sum over a finite conditional distribution (outcomes may repeat).
d counts pairs first touched by this operation. -/
theorem budget (k m u : Nat) (os : List Outcome)
    (ok : ∀ o ∈ os, valid m u o)
    (few : ∀ t : Nat, t*t ≤ m → t*u ≤ m →
      t * (os.map Outcome.d).sum ≤ 6 * m * os.length) :
    phi k m u * os.length ≤ (os.map (children k)).sum + 38*m*os.length := by
  obtain ⟨t,x,y,r⟩ := multiplier k m u
  have sum (ls : List Outcome) (h : ∀ o ∈ ls, valid m u o) :
      phi k m u * ls.length ≤ (ls.map (children k)).sum + 2*m*ls.length +
        6*(t*(ls.map Outcome.d).sum) := by
    induction ls with
    | nil => simp
    | cons o ls ih =>
      obtain ⟨s,g⟩ := List.forall_mem_cons.mp h
      specialize ih g
      have p : phi k m u ≤ children k o + 2*m + 6*(t*o.d) := r _ _ _ _ _ s.1 s.2
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ,Nat.mul_add]
      omega
  have j := sum os ok
  have p := few t x y
  simp only [Nat.mul_assoc] at j p ⊢
  omega

/-- Half sampling charges both directions with one reflected walk each
and at most the expected sampled singleton count in each direction. -/
theorem sample_budget (m u t : Nat) (x : t*t ≤ m) (y : t*u ≤ m)
    (total : Nat) (le : total ≤ 4*walk m id + 2*u*4^m) :
    t*total ≤ 6*m*4^m := by
  have a := Nat.mul_le_mul_left t le
  rw [Nat.mul_add,Nat.mul_left_comm t 4,←Nat.mul_assoc t (2*u),
    Nat.mul_left_comm t 2] at a
  have := scaled_mean m t x
  have := Nat.mul_le_mul_right (4^m) y
  rw [Nat.mul_assoc 2] at a
  rw [Nat.mul_assoc 6]
  omega

end LinearMatroid.HybridStair
