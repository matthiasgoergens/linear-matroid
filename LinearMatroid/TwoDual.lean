import LinearMatroid.TwoFacts

/-! Reversal of a two-ended heap. A batch performs minima before maxima.
Swap only successful operations so even an oversubscribed batch dualises. -/
namespace LinearMatroid.Two
open Offline

def dual : Tree → Tree
  | .nil => .nil
  | .join s t => .join (dual s) (dual t)
  | .batch s xs k j =>
    .batch (dual s) xs (min j (size s + xs.length - k)) (min k (size s + xs.length))

@[simp] theorem ids_dual (s : Tree) : ids (dual s) = ids s := by
  induction s <;> simp_all [dual,ids]

@[simp] theorem size_dual (s : Tree) : size (dual s) = size s := by
  unfold size
  induction s with
  | nil => rfl
  | join s t ih jh => simp [dual,eval,plus,ih,jh]
  | batch s xs k j ih =>
    simp only [dual,size,eval,act,ih]
    omega

private theorem complement_count (xs : IDs) (f : Test) :
    xs.countP f + xs.countP (fun x => !f x) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases e : f x <;> simp [e] <;> omega

/-- Each cheap live item in the original is expensive in the dual.
The analogous correspondence exchanges acceptances and rejections. -/
theorem eval_dual (s : Tree) (f : Test) :
    (eval f s).live + (eval (fun x => !f x) (dual s)).live = size s ∧
    (eval f s).accepted + (eval (fun x => !f x) (dual s)).rejected =
      (eval all s).accepted := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | join s t ih jh =>
    have e : size (.join s t) = size s + size t := rfl
    simp only [e,dual,eval,plus]; omega
  | batch s xs k j ih =>
    have e : size (.batch s xs k j) = size s + xs.length - k - j := rfl
    have c : xs.countP all = xs.length := by simp [all]
    have f' := complement_count xs f
    simp only [e,dual,eval,act,c,live_all,size_eq,size_dual]
    omega

theorem rank_dual (s : Tree) (cl : size s = 0) :
    rank (dual s) + rank s = (ids s).length := by
  have h := (eval_dual s (fun _ => false)).2
  rw [zero_eval] at h
  have m := total_eq all s
  have e : (ids s).countP all = (ids s).length := by simp [all]
  rw [e,TwoEndpoints.total,live_all,cl] at m
  change 0 + rank (dual s) = _ at h
  unfold rank at *
  omega

private theorem cnt_step {w : Weight} {xs : IDs} {x : Nat}
    (nd : xs.Nodup) (hw : injective w) (hx : x ∈ xs) :
    xs.countP (cheap w (w x+1)) = xs.countP (cheap w (w x)) + 1 := by
  have p := List.perm_cons_erase hx
  have ne := (List.nodup_cons.mp (p.nodup_iff.mp nd)).1
  have e : (xs.erase x).countP (cheap w (w x+1)) = (xs.erase x).countP (cheap w (w x)) := by
    apply List.countP_congr
    intro y hy
    have h : w y ≠ w x := fun he => ne (hw y x he ▸ hy)
    simp [cheap]
    omega
  rw [p.countP_eq,p.countP_eq (cheap w (w x)),List.countP_cons,List.countP_cons,e]
  simp [cheap]

theorem hit_dual {s : Tree} {w v : Weight} {x : Nat}
    (nd : (ids s).Nodup) (cl : size s = 0) (hw : injective w)
    (rev : ∀ a ∈ ids s, ∀ b ∈ ids s, v a ≤ v b ↔ w b ≤ w a) (hx : x ∈ ids s) :
    hit v (dual s) x ↔ ¬ hit w s x := by
  have a := (eval_dual s (cheap w (w x))).2
  have b := (eval_dual s (cheap w (w x+1))).2
  have h : eval (fun y => !cheap w (w x) y) (dual s) = eval (cheap v (v x+1)) (dual s) := by
    apply eq_on
    rw [ids_dual]
    intro y hy
    have := rev y hy x hx
    apply Bool.eq_iff_iff.mpr
    simp [cheap]
    omega
  have j : eval (fun y => !cheap w (w x+1) y) (dual s) = eval (cheap v (v x)) (dual s) := by
    apply eq_on
    rw [ids_dual]
    intro y hy
    have := rev x hx y hy
    apply Bool.eq_iff_iff.mpr
    simp [cheap]
    omega
  rw [h] at a
  rw [j] at b
  have l := total_eq (cheap w (w x)) s
  have m := total_eq (cheap w (w x+1)) s
  rw [TwoEndpoints.total] at l
  rw [TwoEndpoints.total,cnt_step nd hw hx] at m
  have u := live_le (cheap w (w x)) s
  have z := live_le (cheap w (w x+1)) s
  unfold hit
  omega
end LinearMatroid.Two

namespace LinearMatroid.Two
open Offline

/-- Only comparisons between labels of the instance are reversed.
All other labels are placed after those of the instance in label order. -/
private def invert (xs : IDs) (w : Weight) : Weight :=
  let M := (xs.map w).sum
  fun x => if x ∈ xs then M - w x else M + 1 + x

private theorem bound {x : Nat} {xs : IDs} (w : Weight) (h : x ∈ xs) :
    w x ≤ (xs.map w).sum := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := ih h; omega

private theorem invert_le {xs : IDs} (w : Weight) {a b : Nat}
    (ha : a ∈ xs) (hb : b ∈ xs) :
    invert xs w a ≤ invert xs w b ↔ w b ≤ w a := by
  have := bound w ha
  have := bound w hb
  simp only [invert,ha,hb,ite_true]
  omega

private theorem invert_out {xs : IDs} (w : Weight) {a b : Nat}
    (ha : a ∈ xs) (hb : b ∉ xs) :
    invert xs w a < invert xs w b := by
  simp only [invert,ha,hb,ite_true,ite_false]; omega

private theorem invert_inj (xs : IDs) {w : Weight} (hw : injective w) :
    injective (invert xs w) := by
  intro a b e
  by_cases ha : a ∈ xs <;> by_cases hb : b ∈ xs
  · exact hw a b (Nat.le_antisymm ((invert_le w hb ha).mp (Nat.le_of_eq e.symm))
      ((invert_le w ha hb).mp (Nat.le_of_eq e)))
  · have := invert_out w ha hb; omega
  · have := invert_out w hb ha; omega
  · simpa [invert,ha,hb] using e

private theorem pull (xs : IDs) {P K : Worlds} {R : Target} {n : Nat}
    (solve : Can P R n) (map : ∀ w, K w → P (invert xs w)) :
    Can K (fun J => ∃ L, R L ∧ ∀ w, J w → L (invert xs w)) n := by
  induction solve generalizing K with
  | leaf g => exact .leaf ⟨_,g,map⟩
  | @ask P R n x y _ _ il ir =>
    by_cases hx : x ∈ xs <;> by_cases hy : y ∈ xs
    · apply Can.ask y x
      · exact il fun w hw => ⟨map w hw.1,(invert_le w hx hy).mpr hw.2⟩
      · exact ir fun w hw => ⟨map w hw.1,mt (invert_le w hx hy).mp hw.2⟩
    · exact (il (K:=K) fun w hw => ⟨map w hw,Nat.le_of_lt (invert_out w hx hy)⟩).mono (by omega)
    · exact (ir (K:=K) fun w hw => ⟨map w hw,Nat.not_le.mpr (invert_out w hy hx)⟩).mono (by omega)
    · by_cases e : x ≤ y
      · exact (il (K:=K) fun w hw => ⟨map w hw,by simp [invert,hx,hy,e]⟩).mono (by omega)
      · exact (ir (K:=K) fun w hw => ⟨map w hw,by simp [invert,hx,hy,e]⟩).mono (by omega)

/-- Reversing a closed tree incurs no additional comparisons. -/
theorem pull_dual {s : Tree} {K : Worlds} {C : Nat}
    (nd : (ids s).Nodup) (cl : size s = 0) (safe : ∀ w, K w → injective w)
    (solve : Can injective (Exact (dual s)) C) : Can K (Exact s) C := by
  apply (pull (ids s) (K:=K) solve (fun w hw => invert_inj _ (safe w hw))).bind (m:=0)
  intro J sub h
  obtain ⟨L,⟨a,ans⟩,p⟩ := h
  refine .leaf ⟨fun x => !a x,fun w hw x hx => ?_⟩
  have r := ans _ (p w hw) x (by rwa [ids_dual])
  have inv := hit_dual (v:=invert (ids s) w) nd cl (safe w (sub w hw))
    (fun _ ha _ hb => invert_le w ha hb) hx
  rw [inv] at r
  cases e : a x <;> simp [e] at r ⊢ <;> exact r

end LinearMatroid.Two
