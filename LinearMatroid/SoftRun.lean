import LinearMatroid.SoftBlock
import LinearMatroid.SoftMark

/-! Executable versions of the representative and certification scans.
Input reports are flattened in order of first disclosure. -/
namespace LinearMatroid.SoftOrder
open Offline

def extreme (w : Weight) (high : Bool) (x : Nat) : IDs → Nat × Nat
  | [] => (x,0)
  | y::ys =>
    let z := if decide (w x ≤ w y) == high then y else x
    let r := extreme w high z ys
    (r.1,r.2+1)

theorem extreme_spec (w : Weight) (high : Bool) (x : Nat) (xs : IDs) :
    let p := extreme w high x xs
    p.1 ∈ x::xs ∧ p.2 = xs.length ∧
    ∀ y ∈ x::xs, if high then w y ≤ w p.1 else w p.1 ≤ w y := by
  induction xs generalizing x with
  | nil => simp [extreme]
  | cons y ys ih =>
    simp only [extreme,List.length_cons]
    have ix := ih x
    have iy := ih y
    clear ih
    cases high <;> by_cases h : w x ≤ w y <;>
      simp [h] at ix iy ⊢ <;> grind

def groups (w : Weight) : IDs → IDs × Nat
  | [] => ([],0)
  | x::xs =>
    let a := extreme w false x (xs.take 3)
    let b := groups w (xs.drop 3)
    (a.1::b.1,a.2+b.2)
termination_by ys => ys.length
decreasing_by simp; omega

theorem groups_spec (w : Weight) (ys : IDs) :
    Pack ys (groups w ys).1 w ∧ (groups w ys).2 ≤ ys.length := by
  induction ys using groups.induct w with
  | case1 => rw [groups]; exact ⟨by constructor <;> simp, Nat.le_refl _⟩
  | case2 x xs ih =>
    obtain ⟨m,len,lo⟩ := extreme_spec w false x (xs.take 3)
    rw [groups]
    constructor
    · apply Pack.step (ys:=x::xs)
      · simpa using ih.1
      · simpa using m
      · simpa using lo
    · have b := ih.2
      simp only [List.length_drop,List.length_take,List.length_cons] at *
      omega

def sample (xs : IDs) (reports : List IDs) (w : Weight) : IDs × Nat :=
  let p := groups w reports.flatten
  (xs.filter (fun x => decide (x ∈ p.1)),p.2)

theorem sample_spec {xs : IDs} {reports : List IDs} {w : Weight} {e : Nat}
    (nd : xs.Nodup) (d : Drain xs reports w e) :
    Good xs (sample xs reports w).1 w e ∧ (sample xs reports w).2 ≤ xs.length := by
  obtain ⟨p,b⟩ := groups_spec w reports.flatten
  rw [(d.perm nd).length_eq] at b
  exact ⟨p.good nd (d.covers nd),b⟩

def certify (xs reps : IDs) (w : Weight) (a : Test) : IDs × Nat :=
  match reps.filter a with
  | [] => ([],0)
  | x::ys =>
    let z := extreme w true x ys
    (xs.filter (fun i => decide (w i ≤ w z.1)), z.2 + xs.length)

theorem certify_spec (xs reps : IDs) (w : Weight) (a : Test) (sub : reps.Sublist xs) :
    (certify xs reps w a).1 = marks xs reps w a ∧
    (certify xs reps w a).2 ≤ 2*xs.length := by
  unfold certify
  cases eq : reps.filter a with
  | nil => simp [marks,eq]
  | cons x ys =>
    obtain ⟨m,len,hi⟩ := extreme_spec w true x ys
    have b := ((List.filter_sublist (p:=a)).trans sub).length_le
    rw [eq,List.length_cons] at b
    rw [←eq] at m hi
    exact ⟨(at_max m (by simpa using hi) xs).symm,by simp only [len]; omega⟩

theorem certificates {xs : IDs} {reports : List IDs} {w : Weight} {e : Nat}
    (nd : xs.Nodup) (d : Drain xs reports w e) (a : Test) :
    let p := sample xs reports w
    let z := certify xs p.1 w a
    p.2 + z.2 ≤ 3*xs.length ∧ 4*p.1.countP a ≤ z.1.length + e + 3 := by
  obtain ⟨good,cost⟩ := sample_spec nd d
  obtain ⟨eq,b⟩ := certify_spec xs _ w a good.sub
  exact ⟨by omega,by rw [eq]; exact many good.upper a⟩

end LinearMatroid.SoftOrder
