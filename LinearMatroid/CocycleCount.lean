import LinearMatroid.QuotaCharge

/-! The counting halves of the cocycle-round lemmas of SPARSE_BINARY.md
(lemmas 2 and 3) and of the flag lemma of FOR_CODEX.md §80.

A queried set is a pair `(P, w)` of a mask and its chosen member, the
would-be minimum. Sizes are taken inside a ground list `xs`. Nothing
here mentions a matroid: that the minimum of a cocycle is a winner
(lemma 1), and that the members of a flag class are losers partnered
with its winner, are not formalised. -/
namespace LinearMatroid.CocycleCount
open Classical Freeze LaminarScreen QuotaCharge
variable {α : Type}

/-- Finding the minimum of sets of sizes `ks` costs `Σ (k − 1)`
comparisons, which is the total size less the number of sets. -/
theorem telescope (ks : List Nat) (pos : ∀ k ∈ ks, 1 ≤ k) :
    (ks.map (· - 1)).sum + ks.length = ks.sum := by
  induction ks with
  | nil => rfl
  | cons k t ih =>
    have := pos k (by simp)
    have := ih (fun j m => pos j (by simp [m]))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem sizeAll (xs : List α) : sizeOfMask (fun _ => True) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x t ih => simp only [sizeOfMask,tally,List.length_cons,ite_true] at ih ⊢; omega

theorem sizePos (P : Mask α) (xs : List α) (x : α) (m : x ∈ xs) (p : P x) :
    1 ≤ sizeOfMask P xs := by
  induction xs with
  | nil => simp at m
  | cons y t ih =>
    simp only [sizeOfMask,tally] at ih ⊢
    by_cases e : x = y
    · subst e; simp [p]
    · have := ih (by simpa [e] using m); omega

/-- Double counting: sets covering each label at most `t` times have
total size at most `t` times the ground list. -/
theorem volume (rows : List (Mask α × α)) (xs : List α) (t : Nat)
    (cover : ∀ x, (rows.map fun r => QuotaCharge.count r.1 x).sum ≤ t) :
    (rows.map fun r => sizeOfMask r.1 xs).sum ≤ t * xs.length := by
  have b := budget (rows.map Prod.fst) xs (fun _ => True) t (by
    intro x
    have := cover x
    simpa [QuotaCharge.count,List.map_map,Function.comp_def] using this)
  simpa [sizeAll,List.map_map,Function.comp_def] using b

/-- SPARSE_BINARY lemma 2, first half. `k` sets, each containing its
chosen label, covering every label at most `t` times, choose at least
`k/t` distinct labels: any list `ws` containing all the chosen labels
has `k ≤ t·|ws|`. Pure counting; that the chosen labels are winners is
lemma 1 and is not formalised. -/
theorem winners (rows : List (Mask α × α)) (ws : List α) (t : Nat)
    (mem : ∀ r ∈ rows, r.1 r.2) (hit : ∀ r ∈ rows, r.2 ∈ ws)
    (cover : ∀ x, (rows.map fun r => QuotaCharge.count r.1 x).sum ≤ t) :
    rows.length ≤ t * ws.length := by
  refine Nat.le_trans ?_ (volume rows ws t cover)
  clear cover
  induction rows with
  | nil => simp
  | cons r rs ih =>
    have := sizePos r.1 ws r.2 (hit r (by simp)) (mem r (by simp))
    have := ih (fun q m => mem q (by simp [m])) (fun q m => hit q (by simp [m]))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

/-- SPARSE_BINARY lemma 2, second half. Taking the minimum of each of
`k` nonempty sets inside `m` labels, each label covered at most `t`
times, costs `Σ (|set| − 1) ≤ t·m − k` comparisons. -/
theorem comparisons (rows : List (Mask α × α)) (xs : List α) (t : Nat)
    (mem : ∀ r ∈ rows, r.1 r.2) (dom : ∀ r ∈ rows, r.2 ∈ xs)
    (cover : ∀ x, (rows.map fun r => QuotaCharge.count r.1 x).sum ≤ t) :
    (rows.map fun r => sizeOfMask r.1 xs - 1).sum + rows.length ≤ t * xs.length := by
  have e := telescope (rows.map fun r => sizeOfMask r.1 xs) (by
    intro k m
    obtain ⟨r,i,rfl⟩ := List.mem_map.mp m
    exact sizePos r.1 xs r.2 (dom r i) (mem r i))
  have v := volume rows xs t cover
  simp only [List.map_map,Function.comp_def,List.length_map] at e
  omega

/-- SPARSE_BINARY lemma 3, cost side. `q` minimum queries on sets of
size at least `g` cost at least `q(g − 1)` comparisons. -/
theorem girth (sizes : List Nat) (g : Nat) (big : ∀ s ∈ sizes, g ≤ s) :
    sizes.length * (g - 1) ≤ (sizes.map (· - 1)).sum := by
  induction sizes with
  | nil => simp
  | cons s t ih =>
    have := big s (by simp)
    have := ih (fun j m => big j (by simp [m]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul]
    omega

/-- Distinct labels drawn from a list are no more numerous than it. -/
theorem distinct (ws ps : List α) (nd : ws.Nodup) (sub : ∀ w ∈ ws, w ∈ ps) :
    ws.length ≤ ps.length := by
  induction ws generalizing ps with
  | nil => simp
  | cons w t ih =>
    have nd' := List.nodup_cons.mp nd
    have := ih (ps.erase w) nd'.2 (fun v m =>
      (List.mem_erase_of_ne (by intro e; subst e; exact nd'.1 m)).mpr
        (sub v (by simp [m])))
    have := List.length_erase_of_mem (sub w (by simp))
    have : 1 ≤ ps.length := List.length_pos_of_mem (sub w (by simp))
    simp only [List.length_cons]
    omega

/-- SPARSE_BINARY lemma 3, the obstruction. If every queried set has
at least `g` members then queries whose chosen labels include `k`
distinct ones cost at least `k(g − 1)` comparisons. Pure counting;
that cocycles of the minor have size at least the cogirth, and that
new winners can only arise as such minima, are not formalised. -/
theorem obstruction (rows : List (Mask α × α)) (xs ws : List α) (g : Nat)
    (big : ∀ r ∈ rows, g ≤ sizeOfMask r.1 xs)
    (nd : ws.Nodup) (won : ∀ w ∈ ws, ∃ r ∈ rows, r.2 = w) :
    ws.length * (g - 1) ≤ (rows.map fun r => sizeOfMask r.1 xs - 1).sum := by
  have d := distinct ws (rows.map Prod.snd) nd (fun w m => by
    obtain ⟨r,i,e⟩ := won w m
    exact List.mem_map.mpr ⟨r,i,e⟩)
  have c := girth (rows.map fun r => sizeOfMask r.1 xs) g (by
    intro k m
    obtain ⟨r,i,rfl⟩ := List.mem_map.mp m
    exact big r i)
  simp only [List.map_map,Function.comp_def,List.length_map] at c d
  exact Nat.le_trans (Nat.mul_le_mul_right _ d) c

/-- FOR_CODEX §80, flag lemma, the counting identity. Along a flag
`∅ = F_0 ⊂ … ⊂ F_r` with classes `K_i = F_i − F_{i−1}` of sizes `ks`,
the losers number `Σ (|K_i| − 1) = |F_r| − r`. -/
theorem flag (ks : List Nat) (pos : ∀ k ∈ ks, 1 ≤ k) :
    (ks.map (· - 1)).sum = ks.sum - ks.length := by
  have := telescope ks pos
  omega

/-- FOR_CODEX §80, flag lemma, the capped sum. `Σ min(|K_i| − 1, k)`
is at most `k·r` and at most the nullity `|F_r| − r`. -/
theorem flagNear (ks : List Nat) (k : Nat) (pos : ∀ s ∈ ks, 1 ≤ s) :
    (ks.map fun s => min (s - 1) k).sum ≤ k * ks.length ∧
    (ks.map fun s => min (s - 1) k).sum ≤ ks.sum - ks.length := by
  rw [← flag ks pos]
  clear pos
  induction ks with
  | nil => simp
  | cons s t ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add]
    omega
end LinearMatroid.CocycleCount
