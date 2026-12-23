import LinearMatroid.ForestRank

/-!
# Selection under hierarchical upper quotas

Each leaf carries an occurrence identifier. A join is a disjoint union
and a cap limits the cardinality of the selection in its entire child.
Feasibility is defined independently of the heap. Optimisation first
maximises cardinality, then weight. The result also maximises the
number of selected items at or above *every* threshold simultaneously.
-/

namespace LinearMatroid.Quota
open Offline Forest

inductive Hierarchy where
  | leaf (x : Nat)
  | join (a b : Hierarchy)
  | cap (k : Nat) (s : Hierarchy)

def labels : Hierarchy → IDs
  | .leaf x => [x]
  | .join a b => labels a ++ labels b
  | .cap _ s => labels s

/-- The same constraints expressed either on IDs (f = id) or on their
images in an injective priority order. Lists represent unordered bags. -/
def Fits (f : Weight) : Hierarchy → IDs → Prop
  | .leaf x, xs => xs = [] ∨ xs = [f x]
  | .join a b, xs => ∃ u v, Fits f a u ∧ Fits f b v ∧ xs.Perm (u ++ v)
  | .cap k s, xs => Fits f s xs ∧ xs.length ≤ k

def Feasible := Fits id

theorem fits_perm {f : Weight} {x y : IDs} {s : Hierarchy}
    (hx : Fits f s x) (h : y.Perm x) : Fits f s y := by
  induction s with
  | leaf a =>
    rw [Fits] at *
    rcases hx with rfl|rfl
    · exact .inl h.eq_nil
    · exact .inr (List.perm_singleton.mp h)
  | join a b =>
    obtain ⟨u,v,hu,hv,p⟩ := hx
    exact ⟨u,v,hu,hv,h.trans p⟩
  | cap k s ih => exact ⟨ih hx.1, h.length_eq.symm ▸ hx.2⟩

theorem fits_sublist {f : Weight} {x y : IDs} {s : Hierarchy}
    (hx : Fits f s x) (h : y.Sublist x) : Fits f s y := by
  induction s generalizing x y with
  | leaf a =>
    simp only [Fits] at *
    rcases hx with rfl|rfl
    · exact .inl (List.sublist_nil.mp h)
    · by_cases hy : y = []
      · exact .inl hy
      · have he := h.length_le
        have hp : 0 < y.length := by cases y <;> simp_all
        exact .inr (h.eq_of_length (by simp at he ⊢; omega))
  | join a b ia ib =>
    obtain ⟨u,v,hu,hv,p⟩ := hx
    obtain ⟨z,hz,sub⟩ := List.exists_perm_sublist h p
    obtain ⟨u',v',rfl,hu',hv'⟩ := List.sublist_append_iff.mp sub
    exact ⟨u',v',ia hu hu',ib hv hv',hz.symm⟩
  | cap k s ih => exact ⟨ih hx.1 h, Nat.le_trans h.length_le hx.2⟩

theorem fits_map {f g : Weight} {s : Hierarchy} {xs : IDs}
    (h : Fits f s xs) : Fits (g ∘ f) s (xs.map g) := by
  induction s generalizing xs with
  | leaf a =>
    simp only [Fits] at *
    rcases h with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  | join a b ia ib =>
    obtain ⟨u,v,hu,hv,p⟩ := h
    exact ⟨_,_,ia hu,ib hv, by simpa only [List.map_append] using p.map g⟩
  | cap k s ih => exact ⟨ih h.1, by simpa using h.2⟩

def pops : Nat → Tree → Tree
  | 0, s => s
  | n+1, s => .pop (pops n s)

/-- Compilation uses sizes only, never scores. -/
def compile : Hierarchy → Tree
  | .leaf x => .push .nil x
  | .join a b => .join (compile a) (compile b)
  | .cap k s => pops (eval (fun _ => true) (compile s) - k) (compile s)

@[simp] theorem ids_pops (n : Nat) (s : Tree) : ids (pops n s) = ids s := by
  induction n <;> simp_all [pops, ids]

@[simp] theorem ids_compile (s : Hierarchy) : ids (compile s) = labels s := by
  induction s <;> simp_all [compile, labels, ids]

theorem length_reference (s : Tree) (w : Weight) :
    (reference w s).live.length = eval (fun _ => true) s := by
  induction s <;> simp_all [reference, eval, Sync.step, Sync.cut]

def above (t : Nat) (l : IDs) := l.length - Sync.low t l

@[simp] theorem above_nil (t : Nat) : above t [] = 0 := rfl

@[simp] theorem above_append (t : Nat) (xs ys : IDs) :
    above t (xs ++ ys) = above t xs + above t ys := by
  have := Sync.low_le t xs
  have := Sync.low_le t ys
  simp only [above, List.length_append, Sync.low_app]
  omega

theorem above_perm {x y : IDs} (h : x.Perm y) (t : Nat) :
    above t x = above t y := by rw [above, above, h.length_eq, Sync.low_perm h]

theorem pop_properties (w : Weight) (n : Nat) (s : Tree) :
    let xs := (reference w s).live
    let ys := (reference w (pops n s)).live
    ys.length = xs.length - n ∧
    (∀ t, above t ys = min (xs.length - n) (above t xs)) ∧
    ∀ h : Hierarchy, Fits w h xs → Fits w h ys := by
  induction n with
  | zero =>
    simp only [pops, Nat.sub_zero]
    exact ⟨trivial, fun t => (Nat.min_eq_right (Nat.sub_le _ _)).symm, fun _ h => h⟩
  | succ n ih =>
    let a := (reference w (pops n s)).live
    change a.length = _ ∧ (∀ t, above t a = _) ∧ (∀ h, _ → Fits w h a) at ih
    change (Sync.cut a 1).live.length = _ ∧ (∀ t, above t (Sync.cut a 1).live = _) ∧
      (∀ h, _ → Fits w h (Sync.cut a 1).live)
    have len : (Sync.cut a 1).live.length = a.length - 1 := by simp [Sync.cut]
    refine ⟨by have := ih.1; omega, ?_, ?_⟩
    · intro t
      have h := ih.2.1 t
      have := ih.1
      unfold above at h ⊢
      rw [len, (Sync.low_cut a 1 t).1]
      omega
    · intro h ok
      exact fits_sublist (fits_perm (ih.2.2 h ok) (List.mergeSort_perm a _))
        (List.drop_sublist 1 _)

end LinearMatroid.Quota

namespace LinearMatroid.Quota
open Offline Forest

/-- All local upper quotas hold, and the resulting bag has at least as many
elements at or above every threshold as any other feasible bag. -/
theorem reference_optimal (s : Hierarchy) (w : Weight) :
    Fits w s (reference w (compile s)).live ∧
    ∀ ys, Fits w s ys → ∀ t, above t ys ≤ above t (reference w (compile s)).live := by
  induction s with
  | leaf x =>
    refine ⟨.inr rfl, ?_⟩
    intro ys hy t
    rcases hy with rfl|rfl
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  | join a b ia ib =>
    refine ⟨⟨_,_,ia.1,ib.1,.refl _⟩, ?_⟩
    intro ys hy t
    obtain ⟨u,v,hu,hv,p⟩ := hy
    simp only [compile, reference, above_perm p, above_append]
    exact Nat.add_le_add (ia.2 u hu t) (ib.2 v hv t)
  | cap k s ih =>
    let n := eval (fun _ => true) (compile s)
    have h := pop_properties w (n-k) (compile s)
    have e : (reference w (compile s)).live.length = n := length_reference _ _
    refine ⟨⟨h.2.2 _ ih.1, ?_⟩, ?_⟩
    · rw [compile, h.1, e]
      omega
    · intro ys hy t
      have hk := hy.2
      have hl := ih.2 ys hy.1 t
      have ht : above t (reference w (compile s)).live ≤ n :=
        Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_eq e)
      have hs : above t ys ≤ ys.length := Nat.sub_le _ _
      rw [compile, h.2.1, e]
      omega

private theorem capped_step (k : Nat) (xs : IDs) :
    (xs.map (min (k+1))).sum = (xs.map (min k)).sum + above (k+1) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : above (k+1) (x::xs) = above (k+1) [x] + above (k+1) xs :=
      above_append (k+1) [x] xs
    simp only [h, List.map_cons, List.sum_cons, ih]
    have e : above (k+1) [x] = min (k+1) x - min k x := by
      simp only [above, List.length_cons, List.length_nil, Sync.low_cons, Sync.low_nil]
      split <;> omega
    rw [e]
    omega

private theorem capped_exact (k : Nat) (xs : IDs) (h : xs.sum ≤ k) :
    (xs.map (min k)).sum = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at *
    rw [ih (by omega)]
    omega

theorem score_le {ys xs : IDs} (h : ∀ t, above t ys ≤ above t xs) : ys.sum ≤ xs.sum := by
  have aux (k : Nat) : (ys.map (min k)).sum ≤ (xs.map (min k)).sum := by
    induction k with
    | zero =>
      have z (l : IDs) : (l.map (min 0)).sum = 0 := by
        induction l <;> simp_all
      rw [z, z]; omega
    | succ k ih => rw [capped_step, capped_step]; exact Nat.add_le_add ih (h _)
  specialize aux (ys.sum+xs.sum)
  rw [capped_exact _ ys (by omega), capped_exact _ xs (by omega)] at aux
  exact aux

theorem above_zero (l : IDs) : above 0 l = l.length := by
  simp [above, Sync.low_zero (show ∀ x ∈ l, 0 ≤ x from fun _ _ => Nat.zero_le _)]

theorem fits_unmap {s : Hierarchy} {w : Weight} (inj : injective w)
    {xs : IDs} (h : Fits w s (xs.map w)) : Feasible s xs := by
  classical
  let back (n : Nat) := if e : ∃ x, w x = n then Classical.choose e else 0
  have hi : back ∘ w = id := by
    funext x
    apply inj
    simp only [Function.comp_apply, id, back]
    rw [dite_eq_left (show ∃ y, w y = w x from ⟨x,rfl⟩)]
    exact Classical.choose_spec (show ∃ y, w y = w x from ⟨x,rfl⟩)
  have z := fits_map (g:=back) h
  rw [List.map_map, hi, List.map_id] at z
  exact z

def Optimal (s : Hierarchy) (w : Weight) (xs : IDs) :=
  Feasible s xs ∧ ∀ ys, Feasible s ys →
    ys.length ≤ xs.length ∧ (ys.map w).sum ≤ (xs.map w).sum ∧
    ∀ t, above t (ys.map w) ≤ above t (xs.map w)

/-- Every correct answer mask for the compiled heap problem selects an
optimal set of original identifiers under the hierarchical quotas. -/
theorem optimal {s : Hierarchy} {w : Weight} {a : Test}
    (nd : (labels s).Nodup) (inj : injective w)
    (ans : ∀ x ∈ labels s, a x = true ↔ won w (compile s) x) :
    Optimal s w ((labels s).filter a) := by
  have perm := (result_correct (s:=compile s) (a:=a) (by simpa) inj (by simpa)).1
  simp only [result, ids_compile] at perm
  have h := reference_optimal s w
  refine ⟨fits_unmap inj (fits_perm h.1 perm), ?_⟩
  intro ys hy
  have h' : Fits w s (ys.map w) := fits_map (f:=id) (g:=w) hy
  have hh (t : Nat) := h.2 (ys.map w) h' t
  have claim (t : Nat) : above t (ys.map w) ≤ above t (((labels s).filter a).map w) := by
    rw [above_perm perm]
    exact hh t
  exact ⟨by simpa only [above_zero, List.length_map] using claim 0, score_le claim, claim⟩

end LinearMatroid.Quota
