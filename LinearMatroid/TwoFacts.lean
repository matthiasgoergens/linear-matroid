import LinearMatroid.TwoCore

namespace LinearMatroid.Two
open Offline
open TwoEndpoints (Counts)

theorem size_eq (f : Test) (s : Tree) : (eval f s).size = size s := by
  unfold size
  induction s <;> simp_all [eval,act,plus]

theorem live_le (f : Test) (s : Tree) : (eval f s).live ≤ size s := by
  rw [← size_eq f]
  induction s <;> simp_all [eval,act,plus] <;> omega

theorem live_all (s : Tree) : (eval all s).live = size s := by
  unfold size
  unfold all; induction s <;> simp_all [eval,act,plus] <;> omega

theorem total_eq (f : Test) (s : Tree) :
    TwoEndpoints.total (eval f s) = (ids s).countP f := by
  induction s <;> simp_all [eval,act,plus,TwoEndpoints.total,ids] <;> omega

theorem eq_on {s : Tree} {f g : Test} (h : ∀ x ∈ ids s, f x = g x) :
    eval f s = eval g s := by
  induction s with
  | nil => rfl
  | join a b ia ib =>
    rw [eval,eval,ia (fun x hx => h x (List.mem_append_left _ hx)),
      ib (fun x hx => h x (List.mem_append_right _ hx))]
  | batch a xs k j ih =>
    rw [eval,eval,ih (fun x hx => h x (List.mem_append_left _ hx)),
      List.countP_congr (p:=f) (q:=g) (l:=xs) (fun x hx => by rw [h x (List.mem_append_right _ hx)])]

theorem zero_eval (s : Tree) :
    eval (fun _ => false) s = ⟨size s,0,0,0⟩ := by
  have h := total_eq (fun _ => false) s
  have e := size_eq (fun _ => false) s
  generalize eval (fun _ => false) s = a at *
  cases a
  simp [TwoEndpoints.total] at h
  simp [Counts.mk.injEq] at *
  omega

theorem hit_agree {w v : Weight} {s : Tree} (h : agrees w v (ids s)) {x : Nat}
    (hx : x ∈ ids s) : hit w s x ↔ hit v s x := by
  have lo : eval (cheap w (w x)) s = eval (cheap v (v x)) s := by
    apply eq_on; intro y hy; have := h x hx y hy; simp [cheap]; omega
  have hi : eval (cheap w (w x+1)) s = eval (cheap v (v x+1)) s := by
    apply eq_on; intro y hy; have := h y hy x hx; simp [cheap]; omega
  rw [hit,hit,lo,hi]

end LinearMatroid.Two
