import LinearMatroid.TwoFacts
import LinearMatroid.TwoMass

namespace LinearMatroid.Two
open Offline
open TwoEndpoints (Counts)

/- For each marked label remove the arrival and cancel one minimum
pop on its way to the root. The second component counts how many
removed labels are still waiting for a minimum pop. -/
private def repair (m : Test) : Tree → Tree × Nat
  | .nil => (.nil,0)
  | .join s t =>
    let a := repair m s
    let b := repair m t
    (.join a.1 b.1, a.2 + b.2)
  | .batch s xs k j =>
    let a := repair m s
    let d := a.2 + xs.countP m
    (.batch a.1 (xs.filter (fun x => !m x)) (k-d) j, d-k)

/-- Prune certified rejections in one traversal without priority queries. -/
def prune (s : Tree) (m : Test) : Tree := (repair m s).1

theorem mass_prune (s : Tree) (m : Test) : mass (prune s m) ≤ mass s := by
  unfold prune
  induction s with
  | nil => exact Nat.le_refl _
  | join a b ia ib => simp only [repair,mass]; omega
  | batch a xs k j ih =>
    have := List.length_filter_le (fun x => !m x) xs
    simp only [repair,mass]; omega

@[simp] theorem prune_ids (s : Tree) (m : Test) :
    ids (prune s m) = (ids s).filter (fun x => !m x) := by
  unfold prune
  induction s <;> simp_all [repair,ids,List.filter_append]

private theorem unchanged {s : Tree} {m : Test}
    (none : ∀ x ∈ ids s, m x ≠ true) : repair m s = (s,0) := by
  induction s with
  | nil => rfl
  | join a b ia ib =>
    rw [repair,ia (fun x hx => none x (List.mem_append_left _ hx)),
      ib (fun x hx => none x (List.mem_append_right _ hx))]
    rfl
  | batch a xs k j ih =>
    have hf : xs.filter (fun x => !m x) = xs := by
      apply List.filter_eq_self.mpr
      intro x hx
      simp [none x (List.mem_append_right _ hx)]
    have hm : xs.countP m = 0 :=
      List.countP_eq_zero.mpr (fun x hx => none x (List.mem_append_right _ hx))
    simp [repair,ih (fun x hx => none x (List.mem_append_left _ hx)),hm,hf]

private def hist (m f : Test) (s : Tree) : Counts × Nat :=
  (eval f (prune s m), (repair m s).2)

private def combine (a b : Counts × Nat) : Counts × Nat :=
  (plus a.1 b.1,a.2+b.2)

private def adjust (m f : Test) (a : Counts × Nat) (xs : IDs) (k j : Nat) : Counts × Nat :=
  let d := a.2 + xs.countP m
  let ys := xs.filter (fun x => !m x)
  (act a.1 ys.length (ys.countP f) (k-d) j,d-k)

private theorem hist_join (m f : Test) (s t : Tree) :
    hist m f (.join s t) = combine (hist m f s) (hist m f t) := rfl

private theorem hist_batch (m f : Test) (s : Tree) (xs : IDs) (k j : Nat) :
    hist m f (.batch s xs k j) = adjust m f (hist m f s) xs k j := rfl

private inductive Hole where
  | start
  | join (a : Hole) (b : Tree)
  | batch (a : Hole) (xs : IDs) (k j : Nat)

private def held (m f : Test) : Hole → Counts × Nat
  | .start => (eval f .nil,1)
  | .join a s => combine (held m f a) (hist m f s)
  | .batch a xs k j => adjust m f (held m f a) xs k j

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
      (∀ f, eval f s = run f (if f x then 1 else 0) c) ∧
      ∀ m f, m x = true → hist m f s = held m f c := by
  induction s with
  | nil => contradiction
  | join s t ia ib =>
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨c,p,e,r⟩ := ia h
      exact ⟨.join c t,p.append_right _,fun f => by rw [eval,e]; rfl,
        fun m f h => by rw [hist_join,r m f h]; rfl⟩
    obtain ⟨c,p,e,r⟩ := ib h
    refine ⟨.join c s,List.perm_append_comm.trans (p.append_right _),fun f => ?_,?_⟩
    · simp only [eval,e,run,plus,Nat.add_comm]
    intro m f h
    rw [hist_join,r m f h]
    simp only [held,combine,plus,Nat.add_comm]
  | batch s xs k j ih =>
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨c,p,e,r⟩ := ih h
      exact ⟨.batch c xs k j,p.append_right _,fun f => by rw [eval,e]; rfl,
        fun m f h => by rw [hist_batch,r m f h]; rfl⟩
    have p := List.perm_cons_erase h
    refine ⟨.batch (.join .start s) (xs.erase x) k j,?_,fun f => ?_,?_⟩
    · simp only [ids,others,List.nil_append]
      exact (p.append_left _).trans List.perm_middle
    · rw [eval,p.length_eq,p.countP_eq]
      simp only [run,plus,act,List.length_cons,List.countP_cons,Counts.mk.injEq]
      omega
    intro m f mx
    have q := p.filter (fun z => !m z)
    simp [mx] at q
    rw [hist_batch]
    simp only [held,adjust,combine,plus,eval,Nat.zero_add,p.countP_eq m,List.countP_cons,
      mx,ite_true,q.length_eq,q.countP_eq,Prod.mk.injEq]
    constructor
    · congr 1 <;> omega
    · omega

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
    ∃ s d, (∀ m f, held m f a = ((hist m f s).1,(hist m f s).2+d)) ∧ Model a s d := by
  induction a with
  | start => exact ⟨.nil,1,fun _ _ => rfl,.refl _,by decide,fun _ => by simp [run,eval]⟩
  | join a t ih =>
    have h : change p a := by simp only [change,run,plus] at *; omega
    obtain ⟨s,d,eq,e,l,m⟩ := ih h
    refine ⟨.join s t,d,?_,e.append_right _,l,fun f => ?_⟩
    · intro mask f
      simp only [held,eq,hist_join,combine,Prod.mk.injEq,true_and]
      omega
    have := m f
    simp only [run,eval,plus]; omega
  | batch a xs k j ih =>
    have r := slopes (f:=p) (g:=p) (fun _ => id) a
    have h : change p a := by
      simp only [change,run,act,Slopes] at ch r ⊢; omega
    obtain ⟨s,d,eq,e,l,m⟩ := ih h
    have ok : d = 1 → k = 0 → 0 < (run p 1 a).size + xs.length - j := by
      have := m p
      simp only [change,run,act,Slopes] at ch r; omega
    refine ⟨.batch s xs (k-d) j,d-k,?_,e.append_right _,by omega,fun f => ?_⟩
    · intro mask f
      simp only [held,eq,hist_batch,adjust,Prod.mk.injEq]
      constructor
      · congr 1; omega
      · omega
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
    ∃ u : Tree, (ids s).Perm (x :: ids u) ∧ size u = size s ∧
      (∀ m f, m x = true → eval f (prune s m) = eval f (prune u m)) ∧ ∀ w, injective w →
      hit w s x → ∀ y, y ≠ x → (hit w u y ↔ hit w s y) := by
  obtain ⟨a,hp,he,hs⟩ := cut hx
  have j := jump hp nd he hv hh
  have ch : change (cheap v (v x)) a := by
    have := (slopes (f:=cheap v (v x)) (g:=cheap v (v x)) (fun _ => id) a).2.2.2.1
    unfold change; omega
  obtain ⟨u,d,hu,p,l,h⟩ := model ch
  have dz : d = 0 := by have := h (cheap v (v x)); omega
  subst d
  refine ⟨u,hp.trans (p.symm.cons x),?_,?_,?_⟩
  · unfold size
    rw [he,ite_eq_left (show all x = true from rfl),(h all).1,Nat.add_zero]
  · intro m f mx
    exact congrArg Prod.fst ((hs m f mx).trans (hu m f))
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

theorem prune_spec (s : Tree) (m : Test) (nd : (ids s).Nodup)
    {w : Weight} (inj : injective w) (ok : ∀ x ∈ ids s, m x = true → hit w s x) :
    (ids (prune s m)).Perm ((ids s).filter (fun x => !(m x))) ∧ size (prune s m) = size s ∧
      ∀ v, injective v → (∀ x ∈ ids s, m x = true → hit v s x) →
        ∀ x, m x = false → (hit v (prune s m) x ↔ hit v s x) := by
  refine ⟨by rw [prune_ids],?_⟩
  induction s using (measure (fun s => (ids s).length)).wf.induction with
  | h s ih =>
    by_cases found : ∃ x ∈ ids s, m x = true
    · obtain ⟨x,hx,mx⟩ := found
      obtain ⟨u,hp,sz,eq,transfer⟩ := one s x hx nd inj (ok x hx mx)
      obtain ⟨nx,und⟩ := List.nodup_cons.mp (hp.nodup_iff.mp nd)
      have dec : (ids u).length < (ids s).length := by rw [hp.length_eq]; simp
      have rem (v : Weight) (hv : injective v) (val : ∀ x ∈ ids s, m x = true → hit v s x) :
          ∀ z ∈ ids u, m z = true → hit v u z := by
        intro z hz mz
        rw [transfer v hv (val x hx mx) z (fun h => nx (h ▸ hz))]
        exact val z (hp.symm.subset (List.mem_cons_of_mem _ hz)) mz
      obtain ⟨st,recH⟩ := ih u dec und (rem w inj ok)
      have e (f : Test) := eq m f mx
      constructor
      · rw [size,e]
        exact st.trans sz
      intro v hv val y my
      have h : hit v (prune s m) y ↔ hit v (prune u m) y := by rw [hit,hit,e,e]
      exact h.trans ((recH v hv (rem v hv val) y my).trans
        (transfer v hv (val x hx mx) y (by intro h; subst y; simp [mx] at my)))
    · have same : prune s m = s := by
        unfold prune
        rw [unchanged (s:=s) (m:=m) (fun x hx mx => found ⟨x,hx,mx⟩)]
      rw [same]
      exact ⟨rfl,fun _ _ _ _ _ => Iff.rfl⟩

theorem reduction (s : Tree) (m : Test) (nd : (ids s).Nodup)
    {w : Weight} (inj : injective w) (ok : ∀ x ∈ ids s, m x = true → hit w s x) :
    ∃ t : Tree, (ids t).Perm ((ids s).filter (fun x => !(m x))) ∧ size t = size s ∧
      ∀ v, injective v → (∀ x ∈ ids s, m x = true → hit v s x) →
        ∀ x, m x = false → (hit v t x ↔ hit v s x) := by
  exact ⟨prune s m,prune_spec s m nd inj ok⟩

end LinearMatroid.Two
