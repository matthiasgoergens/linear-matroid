import LinearMatroid.SampleCut

/-! A block partition may be chosen after simultaneous tests on binary
cuts. Count only the pairs of a residual matching that cross blocks. -/
namespace LinearMatroid.HiddenCuts
open Classical LocalOrder SampleCut
noncomputable section

variable {β : Type}

def hit (S : Mask β) (e : β × β) : Nat :=
  if S e.1 ↔ S e.2 then 0 else 1

def count (es : List (β × β)) (S : Mask β) :=
  (es.map (hit S)).sum

theorem half (cs : List β) (es : List (β × β))
    (sep : ∀ e ∈ es, e.1 ∈ cs ∧ e.1 ≠ e.2) :
    mass cs (fun _ => es.length) = 2 * mass cs (count es) := by
  induction es with
  | nil =>
    have z : mass cs (fun _ => 0) = 0 := by induction cs <;> simp_all [mass]
    change mass cs (fun _ => 0) = 2 * mass cs (fun _ => 0)
    simp [z]
  | cons e es ih =>
    obtain ⟨mem,ne⟩ := sep e (by simp)
    let f := fun S => hit S e
    have step : (fun _ : Mask β => (e::es).length) =
        (fun S => es.length + (f S + f (SampleCut.flip e.1 S))) := by
      funext S
      by_cases l : S e.1 <;> by_cases r : S e.2 <;>
        simp [f,hit,SampleCut.flip,Ne.symm ne,l,r]
    have add : count (e::es) = fun S => f S + count es S := by
      funext S
      simp [count,f]
    rw [step,linear,linear,symmetry cs e.1 mem f,add,linear,
      ih (fun a h => sep a (by simp [h]))]
    omega

private theorem bounded (cs : List β) (f : Mask β → Nat) (b : Nat)
    (h : ∀ S, f S ≤ b) : mass cs f ≤ mass cs (fun _ => b) := by
  induction cs generalizing f with
  | nil => exact h _
  | cons x xs ih => exact Nat.add_le_add (ih f h) (ih _ (fun S => h (SampleCut.flip x S)))

theorem transfer (cs : List β) (es : List (β × β)) (k : Nat)
    (sep : ∀ e ∈ es, e.1 ∈ cs ∧ e.1 ≠ e.2)
    (test : ∀ S, count es S ≤ k) : es.length ≤ 2*k := by
  have const (m : Nat) : mass cs (fun _ => m) = 2^cs.length*m := by
    clear sep
    induction cs with
    | nil => simp [mass]
    | cons c cs ih =>
      simp only [mass,ih,List.length_cons,Nat.pow_succ]
      rw [Nat.mul_right_comm, Nat.mul_two]
  have h := Nat.mul_le_mul_left 2 (bounded cs _ k test)
  rw [← half cs es sep,const,const,Nat.mul_left_comm 2] at h
  exact Nat.le_of_mul_le_mul_left h (by exact Nat.two_pow_pos _)

/-- Units of potential can come from retired mass or rank dispersion.
The statement is independent of how the public split was chosen. -/
inductive Work (a : Nat) : Nat → Nat → Nat → Prop
  | done : Work a 0 0 0
  | step {p q m v e f : Nat}
      (gain : q + m + a*e ≤ p)
      (next : Work a q v f) : Work a p (m+v) (e+f)

theorem charge {a p v f : Nat} (run : Work a p v f) :
    v + a*f ≤ p := by
  induction run with
  | done => simp
  | step gain _ ih => rw [Nat.mul_add]; omega

/-- A hinge in rank density is concave under splitting. If the parent
is on the low side, the high child pays its entire excess. -/
theorem hinge (a b r s t u : Nat) (low : a*(r+t) ≤ b*(s+u)) :
    min (a*r) (b*s) + min (a*t) (b*u) + (a*r - b*s) + (a*t - b*u) =
      min (a*(r+t)) (b*(s+u)) := by
  simp only [Nat.mul_add] at low ⊢
  omega

end
end LinearMatroid.HiddenCuts
