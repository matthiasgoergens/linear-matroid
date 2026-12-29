import Std

/-! The collision and charging steps for the coordinate obstruction. -/
namespace LinearMatroid.CoordinateOwners
variable {ι : Type} [DecidableEq ι]

def erase (i : ι) (x : ι → Nat) (j : ι) := if j = i then 0 else x j

/-- Among eligible rows, only erasing the hidden coordinate can
hit a row free after the private labels are processed. -/
theorem uniqueFree (i j : ι) (x : ι → Nat) (live : x i ≠ 0) :
    erase j x i = 0 ↔ j = i := by
  by_cases h : j = i
  · simp [h, erase]
  · simp [erase, Ne.symm h, live, h]

theorem inactive (i j : ι) (x : ι → Nat) (off : x i = 0) :
    erase j x i = 0 := by simp [erase, off]

/-- A public pair can help on at most one coordinate. -/
theorem collision {i j : ι} {x y : ι → Nat} (ne : x ≠ y)
    (hi : erase i x = erase i y) (hj : erase j x = erase j y) : i = j := by
  apply Classical.byContradiction
  intro h
  apply ne
  funext k
  by_cases e : k = i
  · subst k
    simpa [erase,h] using congrFun hj i
  · simpa [erase,e] using congrFun hi k

/-- Disjoint true exchange intervals cannot use one covering price. -/
theorem oneBlock (b y c z cut : Nat) (sep : y < c ∨ z < b)
    (first : b ≤ cut ∧ cut < y) (second : c ≤ cut ∧ cut < z) : False := by omega

omit [DecidableEq ι] in
/-- With disjoint comparison or peer hits across coordinates, the
sum of hits is at most the number of pairs. -/
def hits {α : Type} (test : α → ι → Bool) (ps : List α) (i : ι) :=
  (ps.filter (fun x => test x i)).length

theorem budget {α : Type} (test : α → ι → Bool)
    (unique : ∀ x i j, test x i → test x j → i = j)
    (ps : List α) (coords : List ι) (nd : coords.Nodup) :
    (coords.map (hits test ps)).sum ≤ ps.length := by
  induction coords generalizing ps with
  | nil => simp
  | cons i is ih =>
    obtain ⟨absent, rest⟩ := List.nodup_cons.mp nd
    let rem := ps.filter fun x => !(test x i)
    have same : is.map (hits test ps) = is.map (hits test rem) := by
      apply List.map_congr_left
      intro j mem
      unfold hits rem
      rw [List.filter_filter]
      congr 2
      funext x
      have bad (a : test x i) (b : test x j) : False :=
        absent ((unique x i j a b).symm ▸ mem)
      cases a : test x i <;> cases b : test x j <;> simp_all
    have part : hits test ps i + rem.length = ps.length := by
      unfold hits rem
      clear same
      suffices ∀ ys : List α, (ys.filter (fun x => test x i)).length +
          (ys.filter (fun x => !(test x i))).length = ys.length from this ps
      intro ys
      induction ys with
      | nil => rfl
      | cons x xs hyp => cases h : test x i <;> simp [h] <;> omega
    simp only [List.map_cons, List.sum_cons, same]
    have := ih rem rest
    omega

omit [DecidableEq ι] in
/-- Each hit block pays at most k demands. The two sorts of hits
can be charged separately. -/
theorem charge (d k demand graph probes : Nat) (peer tested loss : ι → Nat)
    (coords : List ι) (len : coords.length = d)
    (a : (coords.map peer).sum ≤ graph)
    (b : (coords.map tested).sum ≤ probes)
    (bill : ∀ i ∈ coords, demand ≤ loss i + k * (peer i + tested i)) :
    d*demand ≤ (coords.map loss).sum + k * (graph + probes) := by
  suffices ∀ xs : List ι, xs ⊆ coords →
      xs.length*demand ≤ (xs.map loss).sum +
        k * ((xs.map peer).sum + (xs.map tested).sum) by
    rw [← len]
    exact Nat.le_trans (this coords (fun _ h => h))
      (Nat.add_le_add_left (Nat.mul_le_mul_left k (Nat.add_le_add a b)) _)
  intro xs
  induction xs with
  | nil => simp
  | cons i xs ih =>
    intro sub
    have u := bill i (sub (.head _))
    have v := ih (fun _ h => sub (.tail _ h))
    simp only [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons,
      Nat.mul_add] at u v ⊢
    omega
end LinearMatroid.CoordinateOwners
