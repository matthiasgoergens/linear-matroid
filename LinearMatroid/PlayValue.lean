import LinearMatroid.MatroidGeometry

namespace LinearMatroid.Runnable.ClientIndex
open ClientGeometry
variable {r : List Nat → Nat} {E : List Nat} {f : Forced} {H : Nat}
  {R : Words} {lt : Nat → Nat → Bool} {ask : Nat → Nat → StateT Sim Prog Bool}

/-- Any postcondition proved by following the actual answer bits
holds for the terminal list returned by the comparison simulator. -/
theorem play_value (nd : E.Nodup) (size : ∀ y ∈ E, (R y).length = H)
    (answers : Answers r E f H R lt ask) {A : Nat → Nat → Prop} {Q : Endpoints → Prop}
    (runs : Runs R A (tree r E f H) Q) :
    Q ((((play ask (tree r E f H)).run ⟨initial E f,0⟩).val lt).1) := by
  have aux (t : Prog Endpoints) (q : Script) (a : State) (j : Nat)
      (node : AtNode (tree r E f H) q t)
      (path : actual R (tree r E f H) = q ++ actual R t)
      (v : Valid r E f H R q a j) (good : Runs R A t Q) :
      Q ((((play ask t).run ⟨a,q.length⟩).val lt).1) := by
    induction t generalizing q a j with
    | ret z => exact good
    | ask x d k ih =>
      have val := (valid_response nd size answers node v).1
      have next := publish_valid nd size v node path
      rw [Runs] at good
      have tail := ih (bit R x d) _ _ _ (node.extend _) (by
        rw [path,actual,List.append_assoc]; rfl) next good.2
      have bindVal : ((play ask (.ask x d k)).run ⟨a,q.length⟩).val lt =
          ((play ask (k (bit R x d))).run
            ⟨publish (buy (candidates r E f H) R H a x d) q.length (bit R x d), q.length+1⟩).val lt := by
        rw [play]
        exact (val_bind lt ((ask x d).run ⟨a,q.length⟩)
          (fun pair => (play ask (k pair.1)).run pair.2)).trans (by rw [val])
      rw [bindVal]
      simpa using tail
  exact aux _ [] _ 0 (.here _) rfl start runs

def forcedWords (anchors : List Nat) (H : Nat) : Forced :=
  fun x => (anchors.idxOf? x).map (fun j => wordBits (j+1) H)

def rankWords (w : Nat → Nat) (anchors : List Nat) (H : Nat) : Words :=
  fun x => wordBits (anchorRank w anchors x) H

private theorem rank_at (w : Nat → Nat) (x : Nat) (L : List Nat)
    (sorted : L.Pairwise (fun a b => w a < w b)) {j : Nat} (hj : j < L.length)
    (eq : L[j] = x) : anchorRank w L x = j+1 := by
  induction L generalizing j with
  | nil => simp at hj
  | cons y ys ih =>
    obtain ⟨lo,rest⟩ := List.pairwise_cons.mp sorted
    cases j with
    | zero =>
      simp at eq
      subst y
      have empty : ys.filter (fun z => decide (w z ≤ w x)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro z hz
        simp [Nat.not_le_of_lt (lo z hz)]
      simp [anchorRank, empty]
    | succ j =>
      have h : j < ys.length := by simpa using hj
      have e : ys[j] = x := eq
      have le := Nat.le_of_lt (lo x (e ▸ List.getElem_mem h))
      have tail := ih rest h e
      simp only [anchorRank, List.filter_cons, le, decide_true, ↓reduceIte, List.length_cons] at *
      omega

theorem forced_compatible (w : Nat → Nat) (anchors : List Nat) (H : Nat)
    (sorted : anchors.Pairwise (fun a b => w a < w b)) :
    Compatible (forcedWords anchors H) H (rankWords w anchors H) := by
  refine ⟨fun _ => wordBits_length _ _, ?_⟩
  intro x v hv d _
  unfold forcedWords at hv
  obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp hv
  obtain ⟨lt,eq,_⟩ := List.idxOf?_eq_some_iff.mp hj
  unfold rankWords
  rw [rank_at w x anchors sorted lt eq]

end LinearMatroid.Runnable.ClientIndex
