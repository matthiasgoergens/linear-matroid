import LinearMatroid.TwoFacts
import LinearMatroid.TwoSampleDefs

namespace LinearMatroid.Two
open Offline
open TwoEndpoints (Counts)

def Known (K : Worlds) (xs : IDs) := ∀ w v, K w → K v → agrees w v xs

theorem Known.sub {K : Worlds} {xs ys : IDs} (h : Known K xs) (s : ys ⊆ xs) : Known K ys :=
  fun w v hw hv x hx y hy => h w v hw hv x (s hx) y (s hy)

private theorem row (K : Worlds) (x : Nat) (xs : IDs) :
    Can K (fun J => ∀ w v, J w → J v → ∀ y ∈ xs, w x ≤ w y ↔ v x ≤ v y) xs.length := by
  induction xs generalizing K with
  | nil => exact .leaf (by simp)
  | cons y ys ih =>
    apply Can.ask x y
    · apply (ih _).bind (m:=0)
      intro L sub h
      exact .leaf (fun w v hw hv => List.forall_mem_cons.mpr
        ⟨iff_of_true (sub w hw).2 (sub v hv).2,h w v hw hv⟩)
    · apply (ih _).bind (m:=0)
      intro L sub h
      exact .leaf (fun w v hw hv => List.forall_mem_cons.mpr
        ⟨iff_of_false (sub w hw).2 (sub v hv).2,h w v hw hv⟩)

theorem queryBound (B : Nat) (K : Worlds) (xs : IDs) (safe : ∀ w, K w → injective w)
    (le : xs.length ≤ 2*B) : Can K (fun J => Known J xs) (B*xs.length) := by
  suffices h : Can K (fun J => Known J xs) (xs.length*(xs.length-1)/2) by
    apply h.mono
    have b := Nat.mul_le_mul_left xs.length (show xs.length-1 ≤ 2*B by omega)
    rw [Nat.mul_comm xs.length (2*B),Nat.mul_assoc] at b
    omega
  clear le
  induction xs generalizing K with
  | nil => exact .leaf (by simp [Known,agrees])
  | cons x xs ih =>
    have len : (x::xs).length*((x::xs).length-1)/2 =
        xs.length + xs.length*(xs.length-1)/2 := by
      simp only [List.length_cons,Nat.add_sub_cancel,Nat.add_mul,Nat.one_mul,Nat.mul_sub,Nat.mul_one]
      have : xs.length ≤ xs.length*xs.length := Nat.le_mul_self _
      omega
    rw [len]
    apply (row K x xs).bind
    intro J sj r
    apply (ih J (fun w hw => safe w (sj w hw))).bind (m:=0)
    intro L sl h
    apply Can.leaf
    intro w v hw hv i hi j hj
    have e := r w v (sl w hw) (sl v hv)
    rcases List.mem_cons.mp hi with rfl|li <;> rcases List.mem_cons.mp hj with rfl|lj
    · simp
    · exact e j lj
    · by_cases eq : i = j
      · simp [eq]
      have a : w i ≠ w j := fun z => eq (safe w (sj _ (sl _ hw)) _ _ z)
      have b : v i ≠ v j := fun z => eq (safe v (sj _ (sl _ hv)) _ _ z)
      specialize e i li
      omega
    · exact h w v hw hv i li j lj

theorem query (K : Worlds) (xs : IDs) (safe : ∀ w, K w → injective w)
    (le : xs.length ≤ 2816) : Can K (fun J => Known J xs) (1408*xs.length) :=
  queryBound 1408 K xs safe le

theorem arrange {K : Worlds} {xs : IDs} {w : Weight} (hw : K w) (a : Known K xs) :
    ∃ ys : IDs, ys.Perm xs ∧ ∀ v, K v → ys.Pairwise (fun i j => v i ≤ v j) := by
  let le := fun i j => decide (w i ≤ w j)
  have p := List.mergeSort_perm xs le
  refine ⟨_,p,fun v hv => ?_⟩
  have q := List.pairwise_mergeSort (le:=le) (by intros; simp [le] at *; omega)
    (by intros; simp [le] at *; omega) xs
  exact q.imp_of_mem (fun {i j} hi hj e => (a w v hw hv i (p.subset hi) j (p.subset hj)).mp
    (of_decide_eq_true e))

theorem Sorted.weaken {K J : Worlds} {s : Tree} (h : Sorted K s)
    (sub : ∀ v, J v → K v) : Sorted J s := by
  induction s with
  | nil => trivial
  | join a b ia ib => exact ⟨ia h.1,ib h.2⟩
  | batch a xs k j ih => exact ⟨ih h.1,fun v hv => h.2 v (sub v hv)⟩

theorem arrangeTree {K : Worlds} {s : Tree} {w : Weight} (hw : K w) (h : Known K (ids s)) :
    ∃ t, Sorted K t ∧ (ids t).Perm (ids s) ∧ cost t = cost s ∧ ∀ f, eval f t = eval f s := by
  induction s with
  | nil => exact ⟨.nil,trivial,.refl _,rfl,fun _ => rfl⟩
  | join a b ia ib =>
    obtain ⟨x,sx,px,cx,ex⟩ := ia (h.sub (fun _ u => List.mem_append_left _ u))
    obtain ⟨y,sy,py,cy,ey⟩ := ib (h.sub (fun _ u => List.mem_append_right _ u))
    exact ⟨.join x y,⟨sx,sy⟩,px.append py,by simp [cost,cx,cy],fun f => by rw [eval,eval,ex,ey]⟩
  | batch a xs k j ih =>
    obtain ⟨x,sx,px,cx,ex⟩ := ih (h.sub (fun _ u => List.mem_append_left _ u))
    obtain ⟨ys,p,g⟩ := arrange (xs:=xs) hw (h.sub (fun _ u => List.mem_append_right _ u))
    exact ⟨.batch x ys k j,⟨sx,g⟩,px.append p,by simp [cost,cx],
      fun f => by rw [eval,eval,ex,p.length_eq,p.countP_eq]⟩

def bags (f : Test) (r l a : IDs) : Counts :=
  ⟨l.length,r.countP f,l.countP f,a.countP f⟩

private theorem take_count {v : Weight} {l : IDs} (s : l.Pairwise (fun x y => v x ≤ v y))
    (k t : Nat) :
    (l.take k).countP (cheap v t) = min k (l.countP (cheap v t)) ∧
    (l.drop k).countP (cheap v t) = l.countP (cheap v t)-k := by
  have e (xs : IDs) : xs.countP (cheap v t) = Sync.low t (xs.map v) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.countP_cons,cheap,Sync.low_cons] at *; omega
  have z : (l.take k).countP (cheap v t) = min k (l.countP (cheap v t)) := by
    rw [e,e,List.map_take,Sync.low_take _ _ (List.pairwise_map.mpr s)]
  have h := List.countP_append (p:=cheap v t) (l₁:=l.take k) (l₂:=l.drop k)
  rw [List.take_append_drop] at h
  exact ⟨z,by omega⟩

theorem materialize {K : Worlds} {s : Tree} {w : Weight} (hw : K w) (h : Known K (ids s)) :
    ∃ r l a : IDs, (r ++ l ++ a).Perm (ids s) ∧
      ∀ v, K v → ∀ t, eval (cheap v t) s = bags (cheap v t) r l a := by
  induction s with
  | nil => exact ⟨[],[],[],.refl _,fun _ _ _ => rfl⟩
  | join s t is it =>
    obtain ⟨r,l,a,p,e⟩ := is (h.sub (fun _ u => List.mem_append_left _ u))
    obtain ⟨u,b,c,q,d⟩ := it (h.sub (fun _ u => List.mem_append_right _ u))
    refine ⟨r++u,l++b,a++c,?_,fun v hv t => ?_⟩
    · apply List.Perm.trans _ (p.append q)
      rw [List.perm_iff_count]
      intro i
      simp only [List.count_append]
      omega
    · simp [eval,e v hv,d v hv,plus,bags]
  | batch s xs k j ih =>
    obtain ⟨r,l,a,p,e⟩ := ih (h.sub (fun _ u => List.mem_append_left _ u))
    have m : l++xs ⊆ ids (.batch s xs k j) := by
      intro x hx
      rcases List.mem_append.mp hx with q|q
      · exact List.mem_append_left _ (p.subset (by simp [q]))
      · exact List.mem_append_right _ q
    obtain ⟨z,q,g⟩ := arrange hw (h.sub m)
    let n := l.length+xs.length-k-j
    refine ⟨r++z.take k,(z.drop k).take n, (z.drop k).drop n++a,?_,fun v hv t => ?_⟩
    · apply List.Perm.trans _ (p.append_right xs)
      simp only [List.append_assoc,← List.append_assoc ((z.drop k).take n),List.take_append_drop,
        ← List.append_assoc (z.take k),List.take_append_drop]
      apply List.Perm.append_left
      apply (q.append_right a).trans
      simpa only [List.append_assoc] using List.Perm.append_left l (List.perm_append_comm (l₁:=xs) (l₂:=a))
    · have f := take_count (g v hv) k t
      have b := take_count (l:=z.drop k) (g v hv).drop n t
      rw [q.countP_eq,List.countP_append] at f
      simp only [eval,e v hv,bags,act,Counts.mk.injEq,List.countP_append,List.length_take,
        List.length_drop,q.length_eq,List.length_append]
      unfold n at *
      omega

end LinearMatroid.Two
