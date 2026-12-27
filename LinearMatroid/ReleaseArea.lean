import LinearMatroid.ReleaseRange

/-! Packing local release witnesses by residue classes. -/
namespace LinearMatroid.ReleaseArea
open LayoutSlack

/-- In a cross-only solve every displaced row starts on the left and
every new winner lands on the right. Removing far endpoints costs at
most one unit per changed endpoint. -/
theorem shell (r large small farRows farCols area : Nat)
    (loss : large ≤ small + farRows + farCols)
    (travel : r * farRows + r * farCols ≤ area) :
    r * (large - small) ≤ area := by
  have h := Nat.mul_le_mul_left r (show large - small ≤ farRows + farCols by omega)
  rw [Nat.mul_add] at h
  exact Nat.le_trans h travel

def gaps (n : Nat) (w : Nat → Nat) := (List.range n).map fun i => (i,w i)

def mass (n : Nat) (w : Nat → Nat) := ((List.range n).map w).sum

theorem sum_le (f : Nat → Nat) (a m : Nat) (h : ∀ j < m, f j ≤ a) :
    mass m f ≤ m*a := by
  induction m with
  | zero => simp [mass]
  | succ m ih =>
    have x := ih (fun j hj => h j (by omega))
    have y := h m (by omega)
    simp only [mass,List.range_succ,List.map_append,List.sum_append,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,Nat.succ_mul] at *
    omega

theorem step (n r D : Nat) (u v : Nat → Nat) (pos : 0 < r)
    (pack : ∀ j < 4*r, r * toll (gaps n (fun i => v i - u i)) (4*r) j ≤ D) :
    mass n v ≤ mass n u + 4*D := by
  let gs := gaps n (fun i => v i - u i)
  have h := sum_le (fun j => r * toll gs (4*r) j) D (4*r) pack
  have scale (l : List Nat) : (l.map (fun x => r*x)).sum = r*l.sum := by
    induction l <;> simp_all [Nat.mul_add]
  unfold mass at h
  rw [← Function.comp_def (f := (fun x : Nat => r*x)) (g := toll gs (4*r)), ← List.map_map,
    scale, offsets gs (by omega)] at h
  rw [show 4*r*D = r*(4*D) by ac_rfl] at h
  have bound := Nat.le_of_mul_le_mul_left h pos
  suffices k : mass n v ≤ mass n u + (gs.map Prod.snd).sum by omega
  simp only [gs,gaps,mass,List.map_map,Function.comp_def]
  generalize List.range n = l
  induction l <;> simp only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons] <;> omega

theorem dyadic (n D : Nat) (w : Nat → Nat → Nat)
    (base : mass n (w 0) ≤ D)
    (pack : ∀ k j, j < 4*2^k →
      2^k * toll (gaps n (fun i => w (k+1) i - w k i)) (4*2^k) j ≤ D)
    (k : Nat) : mass n (w k) ≤ (1+4*k)*D := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have s := step n (2^k) D (w k) (w (k+1)) (Nat.pow_pos (by decide)) (pack k)
    rw [show 1+4*(k+1) = (1+4*k)+4 by omega,Nat.add_mul]
    omega

end LinearMatroid.ReleaseArea
