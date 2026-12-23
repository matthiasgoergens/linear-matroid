import LinearMatroid.SoftOrder

/-! Each item in first-report order is preceded by at most e larger
items. Its position can be arbitrarily early. -/
namespace LinearMatroid.SoftOrder
open Offline

private theorem complementary (w : Weight) (t : Nat) (ys : IDs) :
    ys.countP (cheap w (t+1)) + ys.countP (fun y => decide (t < w y)) = ys.length := by
  induction ys with
  | nil => rfl
  | cons x xs ih =>
    rw [List.countP_cons,List.countP_cons,List.length_cons]
    simp only [cheap,decide_eq_true_eq] at *
    split <;> split <;> omega

theorem Drain.near {xs : IDs} {reports : List IDs} {w : Weight} {e : Nat}
    (d : Drain xs reports w e) (nd : xs.Nodup) {x : Nat} (hx : x ∈ xs) :
    let ys := reports.flatten
    (ys.take (ys.idxOf x)).countP (fun y => decide (w x < w y)) ≤ e := by
  let ys := reports.flatten
  let f := cheap w (w x+1)
  let n := xs.countP f + e
  obtain ⟨p,h⟩ := d.covers nd
  have early : x ∈ ys.take n := h _ x hx (Nat.lt_succ_self _)
  have pos : ys.idxOf x ≤ n := by
    have z := List.idxOf_lt_length_of_mem early
    have a : ys.idxOf x = (ys.take n).idxOf x := by
      conv => lhs; rw [←List.take_append_drop n ys,List.idxOf_append,ite_eq_left early]
    rw [List.length_take] at z
    omega
  have sub : (ys.take (ys.idxOf x)).Sublist (ys.take n) := by
    have z := List.take_sublist (ys.idxOf x) (ys.take n)
    rwa [List.take_take,Nat.min_eq_left pos] at z
  have zero : (ys.drop n).countP f = 0 := by
    apply List.countP_eq_zero.mpr
    intro y hy cheapY
    have he : y ∈ ys.take n := h _ y (p.subset ((List.drop_sublist n ys).subset hy))
      (of_decide_eq_true cheapY)
    have dis : (ys.take n ++ ys.drop n).Nodup := by
      rw [List.take_append_drop]; exact p.nodup_iff.mpr nd
    exact (List.nodup_append.mp dis).2.2 y he y hy rfl
  have eq := List.countP_append (p:=f) (l₁:=ys.take n) (l₂:=ys.drop n)
  rw [List.take_append_drop,zero,Nat.add_zero] at eq
  have full : (ys.take n).countP f = xs.countP f := eq.symm.trans (p.countP_eq f)
  apply Nat.le_trans (sub.countP_le (p:=fun y => decide (w x < w y)))
  have tot := complementary w (w x) (ys.take n)
  rw [List.length_take,full] at tot
  unfold n at *
  omega

end LinearMatroid.SoftOrder
