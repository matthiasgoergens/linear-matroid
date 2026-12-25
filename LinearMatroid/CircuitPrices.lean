import LinearMatroid.PriceChain
import LinearMatroid.Nomination

namespace LinearMatroid.CircuitPrices
open Runnable Runnable.ExchangeCuts

variable {r : List Nat → Nat} {C E B : List Nat}

/-- If every possible exchange for y is in D, D spans y over C. -/
theorem covered (law : Lawful r) (b : Basis r C E B) {y : Nat}
    (ye : y ∈ E) (yb : y ∉ B) (D : List Nat) (sub : D ⊆ B)
    (h : ∀ x, Exchange r C E B x y → x ∈ D) :
    r (y :: (D ++ C)) ≤ r (D ++ C) := by
  apply Nat.le_of_not_gt
  intro g
  obtain ⟨x,hx,e⟩ := findExchange law b ye yb D (B.filter (fun x => decide (x ∉ D)))
    (by intro z; simp; grind) (by intro z; simp; grind) g
  exact (of_decide_eq_true (List.mem_filter.mp hx).2) (h x e)

/-- A missing partner unique to y guarantees a rank increment even
after adjoining all the other outsiders. -/
theorem fresh (law : Lawful r) (b : Basis r C E B) {x y : Nat}
    (e : Exchange r C E B x y) (D Y : List Nat) (sub : D ⊆ B) (out : x ∉ D)
    (others : ∀ z ∈ Y, z ∈ E ∧ z ∉ B ∧ ¬ Exchange r C E B x z) :
    r (y :: (Y ++ (D ++ C))) = r (Y ++ (D ++ C)) + 1 := by
  let A := B.filter (· != x)
  have stop : r (Y ++ (A ++ C)) = r (A ++ C) := by
    apply spanAll law
    intro z hz
    obtain ⟨ze,zb,no⟩ := others z hz
    apply covered law b ze zb A (List.filter_sublist.subset)
    intro u ex
    have := ex.1
    simp [A]
    grind
  have drop : r (A ++ C) < r (B ++ C) := by
    have len : A.length < B.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨x,e.1,by simp⟩
    unfold A at *
    rw [restrictInd law b, b.2.2.1]
    omega
  have big := mono law (A := y :: (A ++ C)) (B := y :: (Y ++ (A ++ C)))
    (by intro i; simp; grind)
  have eq : r (y :: (A ++ C)) = r (B ++ C) := e.2.2.2
  have := law.diminish y (Y ++ (D ++ C)) (Y ++ (A ++ C))
    (by intro i; simp [A]; grind)
  have := law.step y (Y ++ (D ++ C))
  omega

/-- Exact direct-sum formula. D consists of the contracted basis
elements and the queried surviving insiders. Each queried outsider
contributes one iff some member of its support is still missing. -/
theorem disjointRank (law : Lawful r) (b : Basis r C E B)
    (D Y : List Nat) (sub : D ⊆ B) (nd : Y.Nodup)
    (outside : ∀ y ∈ Y, y ∈ E ∧ y ∉ B)
    (disj : ∀ y ∈ Y, ∀ z ∈ Y, ∀ x, x ∉ D →
      Exchange r C E B x y → Exchange r C E B x z → y = z)
    (test : Nat → Bool)
    (spec : ∀ y ∈ Y, test y = true ↔ ∃ x, x ∉ D ∧ Exchange r C E B x y) :
    r (Y ++ (D ++ C)) = r (D ++ C) + (Y.filter test).length := by
  induction Y with
  | nil => simp
  | cons y Y ih =>
    have tail : Y ⊆ y :: Y := by simp
    have hy : y ∈ y :: Y := by simp
    obtain ⟨miss,un⟩ := List.nodup_cons.mp nd
    specialize ih un (fun z h => outside z (tail h))
      (fun a ha z hz => disj a (tail ha) z (tail hz)) (fun z h => spec z (tail h))
    rw [List.cons_append, List.filter_cons]
    split
    next yes =>
      obtain ⟨x,xout,e⟩ := (spec y hy).mp yes
      have f := fresh law b e D Y sub xout (by
        intro z hz
        exact ⟨(outside z (tail hz)).1, (outside z (tail hz)).2,
          fun ez => miss ((disj z (tail hz) y hy x xout ez e) ▸ hz)⟩)
      rw [f,ih,List.length_cons,Nat.add_assoc]
    next no =>
      have stop := covered law b (outside y hy).1 (outside y hy).2 D sub (by
        intro x ex
        exact Classical.byContradiction fun nx => no ((spec y hy).mpr ⟨x,nx,ex⟩))
      have := law.diminish y (D ++ C) (Y ++ (D ++ C)) (by intro i; simp; grind)
      have := law.step y (Y ++ (D ++ C))
      omega

/-- In an independent set of the interval graph, outside the
contracted complement of the selected sets, supports are disjoint. -/
theorem privateSupports (N T : Nat → Nat → Prop) (Y D : List Nat)
    (kept : ∀ x, x ∉ D → (∃ y ∈ Y, N y x) → ∃ i ∈ Y, T i x)
    (ind : ∀ i ∈ Y, ∀ y ∈ Y, ∀ x, T i x → N y x → i = y)
    (y : Nat) (hy : y ∈ Y) (z : Nat) (hz : z ∈ Y)
    (x : Nat) (out : x ∉ D) (a : N y x) (b : N z x) : y = z := by
  obtain ⟨i,hi,h⟩ := kept x out ⟨y,hy,a⟩
  exact (ind i hi y hy x h a).symm.trans (ind i hi z hz x h b)

theorem pivot (l u : Nat → Nat) (arc : Nat → Nat → Bool)
    (V : List Nat) (j : Nat) (least : ∀ i ∈ V, u j ≤ u i)
    (weak : ∀ i ∈ V, arc i j = true → l i ≤ u j)
    (valid : l j ≤ u j) (i : Nat) (hi : i ∈ V) (drop : i = j ∨ arc i j = true) :
    l i ≤ u j ∧ u j ≤ u i :=
  ⟨drop.elim (fun e => e.symm ▸ valid : i = j → l i ≤ u j) (weak i hi),least i hi⟩

theorem transpose (g : Nat → Nat → Bool) (A B : List Nat) :
    (A.map fun i => (B.filter (g i)).length).sum =
    (B.map fun j => (A.filter fun i => g i j).length).sum := by
  induction A with
  | nil =>
    simp
    induction B with
    | nil => rfl
    | cons j B ih => rw [List.map_cons,List.sum_cons,← ih,Nat.zero_add]
  | cons i A ih =>
    rw [List.map_cons,List.sum_cons,ih]
    clear ih
    induction B with
    | nil => simp
    | cons j B ih =>
      simp only [List.filter_cons] at ih
      cases h : g i j <;> simp only [List.map_cons,List.sum_cons,List.filter_cons,h,
        Bool.false_eq_true,↓reduceIte,List.length_cons] <;> omega

theorem cheap (g : Nat → Nat → Bool) (V : List Nat) (d : Nat)
    (ne : V ≠ []) (deg : ∀ j ∈ V, (V.filter fun i => g i j).length ≤ d) :
    ∃ i ∈ V, (V.filter (g i)).length ≤ d := by
  apply Classical.byContradiction
  intro no
  have cmp (L : List Nat) (sub : L ⊆ V) :
      (L.map fun j => (V.filter fun i => g i j).length).sum + L.length ≤
      (L.map fun i => (V.filter (g i)).length).sum := by
    induction L with
    | nil => simp
    | cons i L ih =>
      specialize ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      have hi := sub (show i ∈ i :: L by simp)
      have := deg i hi
      have bad : ¬(V.filter (g i)).length ≤ d := fun h => no ⟨i,hi,h⟩
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have s := cmp V (fun _ h => h)
  rw [transpose g V V] at s
  exact ne (List.eq_nil_of_length_eq_zero (by omega))

def Indep (g : Nat → Nat → Bool) (L : List Nat) :=
  L.Nodup ∧ ∀ x ∈ L, ∀ y ∈ L, x ≠ y → g x y = false

/-- Bound the size of the candidate list given the current indegree.
Apply to the list of vertices with indegree at most d. -/
theorem choices (g : Nat → Nat → Bool) (d t : Nat) (V : List Nat) (nd : V.Nodup)
    (deg : ∀ j ∈ V, (V.filter fun i => g i j).length ≤ d)
    (small : ∀ U ⊆ V, Indep g U → U.length ≤ t) :
    V.length ≤ t * (2*d+1) := by
  induction t generalizing V with
  | zero =>
    cases V with
    | nil => simp
    | cons i xs =>
      have := small [i] (by simp) (by simp [Indep])
      simp at this
  | succ t ih =>
    by_cases ne : V = []
    · simp [ne]
    obtain ⟨i,hi,out⟩ := cheap g V d ne deg
    let A := V.filter (fun j => decide (j ≠ i) && !g i j && !g j i)
    have sub : A ⊆ V := List.filter_sublist.subset
    have rest := ih A (nd.filter _) (by
      intro j hj
      exact Nat.le_trans (List.Sublist.length_le
        ((show A.Sublist V from List.filter_sublist).filter _)) (deg j (sub hj))) (by
      intro U u ok
      have off (j : Nat) (h : j ∈ U) : j ≠ i ∧ g i j = false ∧ g j i = false := by
        have a := u h
        simp [A] at a
        grind
      have z := small (i :: U) (by intro j; simp; grind) (by
        refine ⟨List.nodup_cons.mpr ⟨fun h => (off i h).1 rfl,ok.1⟩,?_⟩
        have := ok.2
        simp only [List.mem_cons]
        grind)
      simp at z
      exact z)
    have cover : V ⊆ i :: (V.filter (g i) ++ (V.filter fun j => g j i) ++ A) := by
      intro j
      simp [A]
      grind
    have count := nd.length_le_of_subset cover
    simp only [List.length_cons,List.length_append] at count
    have := deg i hi
    rw [Nat.succ_mul]
    omega

theorem initialSuspension (h w : Nat → Nat) (k z : Nat)
    (step : ∀ j, j < k → h (j+1) ≤ h j + w j)
    (score : ∀ j, j ≤ k → w j ≤ 3*h j + z) :
    w k ≤ 4^k * (3*h 0 + z) := by
  have bound (i : Nat) (le : i ≤ k) : 3*h i + z ≤ 4^i * (3*h 0 + z) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := step i le
      have := score i (by omega)
      specialize ih (by omega)
      rw [Nat.pow_succ,Nat.mul_comm (4^i),Nat.mul_assoc]
      omega
  exact Nat.le_trans (score k (by omega)) (bound k (by omega))

end LinearMatroid.CircuitPrices
