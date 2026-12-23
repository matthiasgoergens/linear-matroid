import LinearMatroid.TwoFacts

namespace LinearMatroid.Two
open Offline
open TwoEndpoints (Counts)

private inductive Hole where
  | start
  | join (a : Hole) (b : Tree)
  | batch (a : Hole) (xs : IDs) (k j : Nat)

private def run (f : Test) (b : Nat) : Hole → Counts
  | .start => ⟨1,0,b,0⟩
  | .join a s => plus (run f b a) (eval f s)
  | .batch a xs k j => act (run f b a) xs.length (xs.countP f) k j

private def others : Hole → IDs
  | .start => []
  | .join a s => others a ++ ids s
  | .batch a xs _ _ => others a ++ xs

private theorem cut {s : Tree} {x : Nat} (hx : x ∈ ids s) :
    ∃ c, (ids s).Perm (x :: others c) ∧
      ∀ f, eval f s = run f (if f x then 1 else 0) c := by
  induction s with
  | nil => contradiction
  | join s t ia ib =>
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨c,p,e⟩ := ia h
      exact ⟨.join c t,p.append_right _,fun f => by rw [eval,e]; rfl⟩
    obtain ⟨c,p,e⟩ := ib h
    refine ⟨.join c s,List.perm_append_comm.trans (p.append_right _),fun f => ?_⟩
    simp only [eval,e,run,plus,Nat.add_comm]
  | batch s xs k j ih =>
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨c,p,e⟩ := ih h
      exact ⟨.batch c xs k j,p.append_right _,fun f => by rw [eval,e]; rfl⟩
    have p := List.perm_cons_erase h
    refine ⟨.batch (.join .start s) (xs.erase x) k j,?_,fun f => ?_⟩
    · simp only [ids,others,List.nil_append]
      exact (p.append_left _).trans List.perm_middle
    rw [eval,p.length_eq,p.countP_eq]
    simp only [run,plus,act,List.length_cons,List.countP_cons,Counts.mk.injEq]
    omega

private theorem same {f g : Test} (a : Hole) (h : ∀ x ∈ others a, f x = g x) (b : Nat) :
    run f b a = run g b a := by
  induction a with
  | start => rfl
  | join a s ih =>
    rw [run,run,ih (fun x hx => h x (List.mem_append_left _ hx)),
      eq_on (s:=s) (f:=f) (g:=g) (fun x hx => h x (List.mem_append_right _ hx))]
  | batch a xs k j ih =>
    rw [run,run,ih (fun x hx => h x (List.mem_append_left _ hx)),
      List.countP_congr (p:=f) (q:=g) (l:=xs) (fun x hx => by rw [h x (List.mem_append_right _ hx)])]

private theorem mono {f g : Test} (h : ∀ x, f x = true → g x = true) (xs : IDs) :
    xs.countP f ≤ xs.countP g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    specialize h x
    rw [List.countP_cons,List.countP_cons]
    split <;> split <;> first | omega | contradiction | solve | exfalso; apply ‹g x ≠ true›; exact h (by assumption)

private theorem mono_tree {f g : Test} (h : ∀ x, f x = true → g x = true) (s : Tree) :
    (eval f s).live ≤ (eval g s).live := by
  induction s with
  | nil => exact Nat.le_refl _
  | join a b ia ib => exact Nat.add_le_add ia ib
  | batch a xs k j ih =>
    have := mono h xs
    simp only [eval,act,size_eq]; omega

private def Slopes (a b c d : Counts) : Prop :=
  a.size = b.size ∧ a.size = c.size ∧ a.size = d.size ∧
  a.live ≤ b.live ∧ c.live ≤ d.live ∧ a.live ≤ c.live ∧
  a.rejected ≤ b.rejected ∧ b.rejected+b.live ≤ a.rejected+a.live+1 ∧
  c.rejected ≤ d.rejected ∧ d.rejected+d.live ≤ c.rejected+c.live+1 ∧
  d.rejected+a.rejected ≤ b.rejected+c.rejected ∧
  d.rejected+d.live+a.rejected+a.live ≤ b.rejected+b.live+c.rejected+c.live

set_option maxHeartbeats 2000000 in
private theorem slopes {f g : Test} (h : ∀ x, f x = true → g x = true) (a : Hole) :
    Slopes (run f 0 a) (run f 1 a) (run g 0 a) (run g 1 a) := by
  induction a with
  | start => simp [Slopes,run]
  | join a s ih =>
    have := mono_tree h s
    simp only [run,Slopes,plus,size_eq] at *
    omega
  | batch a xs k j ih =>
    have := mono h xs
    simp only [Slopes,run,act] at *
    omega

private def change (f : Test) (a : Hole) :=
  (run f 0 a).rejected + (run f 0 a).live < (run f 1 a).rejected + (run f 1 a).live

private def Model (a : Hole) (s : Tree) (d : Nat) :=
  (ids s).Perm (others a) ∧ d ≤ 1 ∧
  ∀ f, (run f 1 a).size = (eval f s).size+d ∧
    (run f 1 a).live = (eval f s).live+d ∧
    (run f 1 a).rejected + d = (eval f s).rejected+1 ∧
    (d = 1 → (run f 0 a).rejected = (run f 1 a).rejected)

private theorem model {a : Hole} {p : Test} (ch : change p a) :
    ∃ s d, Model a s d := by
  induction a with
  | start => exact ⟨.nil,1,.refl _,by decide,fun _ => by simp [run,eval]⟩
  | join a t ih =>
    have h : change p a := by simp only [change,run,plus] at *; omega
    obtain ⟨s,d,e,l,m⟩ := ih h
    refine ⟨.join s t,d,e.append_right _,l,fun f => ?_⟩
    have := m f
    simp only [run,eval,plus]; omega
  | batch a xs k j ih =>
    have r := slopes (f:=p) (g:=p) (fun _ => id) a
    have h : change p a := by
      simp only [change,run,act,Slopes] at ch r ⊢; omega
    obtain ⟨s,d,e,l,m⟩ := ih h
    have ok : d = 1 → k = 0 → 0 < (run p 1 a).size + xs.length - j := by
      have := m p
      simp only [change,run,act,Slopes] at ch r; omega
    refine ⟨.batch s xs (k-d) j,d-k,e.append_right _,by omega,fun f => ?_⟩
    have := m f
    have z := (slopes (f:=p) (g:=all) (by simp [all]) a).2.2.1
    have y := (slopes (f:=f) (g:=all) (by simp [all]) a).2.2.1
    have w := (slopes (f:=p) (g:=p) (fun _ => id) a).1
    have u := (slopes (f:=f) (g:=f) (fun _ => id) a).1
    simp only [run,eval,act]
    omega

private theorem jump {w : Weight} {s : Tree} {a : Hole} {x : Nat}
    (hp : (ids s).Perm (x :: others a)) (nd : (ids s).Nodup)
    (he : ∀ f, eval f s = run f (if f x then 1 else 0) a)
    (inj : injective w) (hh : hit w s x) :
    (run (cheap w (w x)) 0 a).rejected < (run (cheap w (w x)) 1 a).rejected := by
  have nx := (List.nodup_cons.mp (hp.nodup_iff.mp nd)).1
  have eq : ∀ y ∈ others a, cheap w (w x) y = cheap w (w x+1) y := by
    intro y hy
    have ne : w y ≠ w x := fun e => nx (inj y x e ▸ hy)
    simp [cheap]; omega
  unfold hit at hh
  rw [he,he,←same a eq] at hh
  simpa [cheap] using hh

private theorem one (s : Tree) (x : Nat) (hx : x ∈ ids s)
    (nd : (ids s).Nodup) {v : Weight} (hv : injective v) (hh : hit v s x) :
    ∃ u : Tree, (ids s).Perm (x :: ids u) ∧ size u = size s ∧ ∀ w, injective w →
      hit w s x → ∀ y, y ≠ x → (hit w u y ↔ hit w s y) := by
  obtain ⟨a,hp,he⟩ := cut hx
  have j := jump hp nd he hv hh
  have ch : change (cheap v (v x)) a := by
    have := (slopes (f:=cheap v (v x)) (g:=cheap v (v x)) (fun _ => id) a).2.2.2.1
    unfold change; omega
  obtain ⟨u,d,p,l,h⟩ := model ch
  have dz : d = 0 := by have := h (cheap v (v x)); omega
  subst d
  refine ⟨u,hp.trans (p.symm.cons x),?_,?_⟩
  · unfold size
    rw [he,ite_eq_left (show all x = true from rfl),(h all).1,Nat.add_zero]
  intro w inj win y ne
  have e := jump hp nd he inj win
  have diff (t : Nat) : (eval (cheap w t) s).rejected =
      (eval (cheap w t) u).rejected + if cheap w t x then 1 else 0 := by
    have m := h (cheap w t)
    rw [he]
    split
    · omega
    next no =>
      have le : t ≤ w x := by simp [cheap] at no; omega
      have z := slopes (f:=cheap w t) (g:=cheap w (w x)) (by simp [cheap]; omega) a
      unfold Slopes at z
      omega
  have nn : w y ≠ w x := fun e => ne (inj y x e)
  have c : cheap w (w y+1) x = cheap w (w y) x := by simp [cheap]; omega
  rw [hit,hit,diff,diff,c,Nat.add_lt_add_iff_right]

theorem reduction (s : Tree) (m : Test) (nd : (ids s).Nodup)
    {w : Weight} (inj : injective w) (ok : ∀ x ∈ ids s, m x = true → hit w s x) :
    ∃ t : Tree, (ids t).Perm ((ids s).filter (fun x => !(m x))) ∧ size t = size s ∧
      ∀ v, injective v → (∀ x ∈ ids s, m x = true → hit v s x) →
        ∀ x, m x = false → (hit v t x ↔ hit v s x) := by
  induction s using (measure (fun s => (ids s).length)).wf.induction with
  | h s ih =>
    by_cases found : ∃ x ∈ ids s, m x = true
    · obtain ⟨x,hx,mx⟩ := found
      obtain ⟨u,hp,sz,transfer⟩ := one s x hx nd inj (ok x hx mx)
      obtain ⟨nx,und⟩ := List.nodup_cons.mp (hp.nodup_iff.mp nd)
      have dec : (ids u).length < (ids s).length := by rw [hp.length_eq]; simp
      have rem (v : Weight) (hv : injective v) (val : ∀ x ∈ ids s, m x = true → hit v s x) :
          ∀ z ∈ ids u, m z = true → hit v u z := by
        intro z hz mz
        rw [transfer v hv (val x hx mx) z (fun h => nx (h ▸ hz))]
        exact val z (hp.symm.subset (List.mem_cons_of_mem _ hz)) mz
      obtain ⟨t,pt,st,recH⟩ := ih u dec und (rem w inj ok)
      refine ⟨t,?_,st.trans sz,?_⟩
      · apply pt.trans
        have p := hp.symm.filter (fun x => !(m x))
        simpa [mx] using p
      intro v hv val y my
      exact (recH v hv (rem v hv val) y my).trans
        (transfer v hv (val x hx mx) y (by intro h; subst y; simp [mx] at my))
    · refine ⟨s,?_,rfl,fun _ _ _ _ _ => Iff.rfl⟩
      have hf : (ids s).filter (fun x => !(m x)) = ids s := by
        apply List.filter_eq_self.mpr
        intro x hx
        have : m x ≠ true := fun h => found ⟨x,hx,h⟩
        simp [this]
      rw [hf]

end LinearMatroid.Two
