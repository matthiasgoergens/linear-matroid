import LinearMatroid.ComponentFold
namespace LinearMatroid.Runnable.ExchangeCuts
variable {r : List Nat → Nat} (law : Lawful r)

def Basis (r : List Nat → Nat) (C E B : List Nat) : Prop :=
  B ⊆ E ∧ B.Nodup ∧ r (B ++ C) = r C + B.length ∧ r (B ++ C) = r (E ++ C)

def greedy (r : List Nat → Nat) (C B L : List Nat) :=
  L.foldl (fun b x => if r (b ++ C) < r (x :: (b ++ C)) then b ++ [x] else b) B

include law
theorem mono {A B : List Nat} (s : A ⊆ B) : r A ≤ r B := by
  have grow (L : List Nat) : r A ≤ r (L ++ A) := by
    induction L with
    | nil => exact Nat.le_refl _
    | cons x l ih => exact Nat.le_trans ih (law.step x _).1
  have e := law.ext (B ++ A) B (by simp; grind)
  rw [← e]
  exact grow B

theorem addBound (A C : List Nat) : r (A ++ C) ≤ r C + A.length := by
  induction A with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons]
    have := law.step x (xs ++ C)
    omega

theorem spanAll (A C : List Nat) (h : ∀ x ∈ A, r (x :: C) ≤ r C) :
    r (A ++ C) = r C := by
  induction A with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.forall_mem_cons.mp h
    have := law.diminish x C (xs ++ C) (by simp; grind)
    have := law.step x (xs ++ C)
    rw [List.cons_append]
    specialize ih ht
    omega

theorem greedyAux (C B L : List Nat) (nd : B.Nodup) (ind : r (B ++ C) = r C + B.length) :
    let F := greedy r C B L
    B ⊆ F ∧ F ⊆ B ++ L ∧ F.Nodup ∧ r (F ++ C) = r C + F.length ∧
      ∀ y ∈ L, r (y :: (F ++ C)) ≤ r (F ++ C) := by
  induction L generalizing B with
  | nil => simp [greedy, nd, ind]
  | cons x xs ih =>
    simp only [greedy, List.foldl_cons] at *
    split
    next hx =>
      have out : x ∉ B := by
        intro xm
        have := law.ext (x :: (B ++ C)) (B ++ C) (by simp; grind)
        omega
      have e := law.ext ((B ++ [x]) ++ C) (x :: (B ++ C)) (by simp; grind)
      have step := law.step x (B ++ C)
      obtain ⟨s,t,u,v,k⟩ := ih (B ++ [x]) (by simp [List.nodup_append, nd]; grind)
        (by rw [e, List.length_append]; simp; omega)
      refine ⟨List.Subset.trans (by simp) s, by simpa using t, u,v, ?_⟩
      rw [List.forall_mem_cons]
      refine ⟨Nat.le_of_eq (law.ext _ _ ?_), k⟩
      have := s (show x ∈ B ++ [x] by simp)
      simp; grind
    next hx =>
      obtain ⟨s,t,u,v,k⟩ := ih B nd ind
      refine ⟨s, List.Subset.trans t (by intro z; simp; grind),u,v, ?_⟩
      rw [List.forall_mem_cons]
      refine ⟨?_,k⟩
      have := law.diminish x (B ++ C) (greedy r C B xs ++ C) (by intro y; simp; grind [greedy])
      unfold greedy at this
      omega

theorem greedyBasis (C E : List Nat) : Basis r C E (greedy r C [] E) := by
  obtain ⟨_,s,u,v,k⟩ := greedyAux law C [] E (by simp) (by simp)
  rw [List.nil_append] at s
  refine ⟨s,u,v,?_⟩
  rw [← spanAll law E _ k]
  apply law.ext
  intro x
  simp
  grind

variable {C E B : List Nat}
theorem restrictInd (b : Basis r C E B) (p : Nat → Bool) :
    r (B.filter p ++ C) = r C + (B.filter p).length := by
  have h := addBound law (B.filter (fun x => !p x)) (B.filter p ++ C)
  rw [law.ext _ (B ++ C) (by intro x; simp; cases p x <;> simp), b.2.2.1] at h
  have l := (List.filter_append_perm p B).length_eq
  rw [List.length_append] at l
  have := addBound law (B.filter p) C
  omega

omit law in
def Exchange (r : List Nat → Nat) (C E B : List Nat) (x y : Nat) : Prop :=
  x ∈ B ∧ y ∈ E ∧ y ∉ B ∧ r (y :: (B.filter (· != x) ++ C)) = r (B ++ C)

theorem blocking (b : Basis r C E B) {x y : Nat} (xb : x ∈ B) (ye : y ∈ E) (yb : y ∉ B)
    {D : List Nat} (sub : D ⊆ B) (out : x ∉ D)
    (g : r (D ++ C) < r (y :: (D ++ C)))
    (stop : r (y :: x :: (D ++ C)) ≤ r (x :: (D ++ C))) : Exchange r C E B x y := by
  refine ⟨xb, ye, yb, ?_⟩
  let A := B.filter (· != x) ++ C
  have h := law.diminish x (y :: (D ++ C)) (y :: A)
    (by intro z; simp [A]; grind)
  rw [law.ext (x :: y :: (D ++ C)) (y :: x :: (D ++ C)) (by simp; grind)] at h
  have := law.step x (D ++ C)
  have lo := mono law (A := B ++ C) (B := x :: y :: A) (by intro z; simp [A]; grind)
  have hi := mono law (A := y :: A) (B := E ++ C)
    (by have s := b.1; intro z; simp [A]; grind)
  rw [← b.2.2.2] at hi
  change r (y :: A) = _
  omega

/-- Add missing basis members until the first one blocking y. -/
theorem findExchange (b : Basis r C E B) {y : Nat} (ye : y ∈ E) (yb : y ∉ B)
    (D L : List Nat) (ss : D ++ L ⊆ B) (full : B ⊆ D ++ L)
    (g : r (D ++ C) < r (y :: (D ++ C))) :
    ∃ x ∈ L, Exchange r C E B x y := by
  induction L generalizing D with
  | nil =>
    have h := mono law (A := y :: (D ++ C)) (B := E ++ C)
      (by have s := b.1; intro z; simp at *; grind)
    have k := mono law (A := B ++ C) (B := D ++ C) (by simp at full; intro z; simp; grind)
    rw [← b.2.2.2] at h
    omega
  | cons x xs ih =>
    by_cases gain : r (x :: (D ++ C)) < r (y :: x :: (D ++ C))
    · obtain ⟨z, hz, e⟩ := ih (x :: D) (by intro a; simp at *; grind)
        (by intro a; simp at *; grind) gain
      exact ⟨z,List.mem_cons_of_mem _ hz,e⟩
    · have out : x ∉ D := by
        intro xd
        rw [law.ext (x :: _) (D ++ C) (by simp; grind),
          law.ext (y :: x :: _) (y :: (D ++ C)) (by simp; grind)] at gain
        contradiction
      exact ⟨x, by simp, blocking law b (ss (by simp)) ye yb
        (fun _ h => ss (List.mem_append_left _ h)) out g (Nat.le_of_not_lt gain)⟩

/-- A tight side contains every basis partner of each loser inside. -/
theorem tight (b : Basis r C E B) (p : Nat → Bool) :
    r (E.filter p ++ C) = r C + (B.filter p).length ↔
      ∀ x y, Exchange r C E B x y → p y = true → p x = true := by
  have s := b.1
  constructor
  · intro h x y e py
    obtain ⟨xb, ye, _, swap⟩ := e
    by_cases px : p x = true
    · exact px
    have sub : B.filter p ++ C ⊆ B.filter (· != x) ++ C := by intro z; simp; grind
    have gain := law.diminish y _ _ sub
    have l : (B.filter (· != x)).length < B.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨x, xb, by simp⟩
    have u := mono law (A := y :: (B.filter p ++ C)) (B := E.filter p ++ C)
      (by intro z; simp; grind)
    rw [swap, b.2.2.1, restrictInd law b p] at gain
    have := addBound law (B.filter (· != x)) C
    omega
  · intro h
    have sp : ∀ y ∈ E.filter p, r (y :: (B.filter p ++ C)) ≤ r (B.filter p ++ C) := by
      intro y hy
      obtain ⟨ye, py⟩ := List.mem_filter.mp hy
      by_cases yb : y ∈ B
      · exact Nat.le_of_eq (law.ext _ _ (by intro z; simp; grind))
      apply Nat.le_of_not_lt
      intro g
      have perm := List.filter_append_perm p B
      obtain ⟨x, hx, e⟩ := findExchange law b ye yb _ _ perm.subset perm.symm.subset g
      have := h x y e py
      simp [this] at hx
    have v := spanAll law _ _ sp
    rw [law.ext _ (E.filter p ++ C) (by intro z; simp; grind), restrictInd law b p] at v
    exact v

theorem cut (b : Basis r C E B) (p : Nat → Bool) :
    (∀ x y, Exchange r C E B x y → p x = p y) ↔
      r (E.filter p ++ C) + r (E.filter (fun x => !p x) ++ C) = r (E ++ C) + r C := by
  let q := fun x => !p x
  have l := (List.filter_append_perm p B).length_eq
  rw [List.length_append] at l
  have base := b.2.2
  have lower (a : Nat → Bool) : r C + (B.filter a).length ≤ r (E.filter a ++ C) := by
    rw [← restrictInd law b a]
    have s := b.1
    exact mono law (by intro z; simp; grind)
  constructor
  · intro h
    have hp := (tight law b p).mpr (fun x y e => by rw [h x y e]; simp)
    have hq := (tight law b q).mpr (fun x y e => by simp [q, h x y e])
    unfold q at hq
    omega
  · intro eq x y e
    have lp := lower p
    have lq := lower q
    have hp := (tight law b p).mp (by unfold q at lq; omega) x y e
    have hq := (tight law b q).mp (by unfold q at *; omega) x y e
    unfold q at hq
    cases ax : p x <;> cases ay : p y <;> simp_all

open ComponentFold

theorem components_cut (C E : List Nat) (p : Nat → Bool) :
    constant p (components r C E) ↔
    r (E.filter p ++ C) + r (E.filter (fun x => !p x) ++ C) = r (E ++ C) + r C := by
  rw [components_constant, ← cut law (greedyBasis law C E) p]
  constructor
  · intro h x y e
    exact h (x,y) ((mem_links _ _ _ _ _ _).mpr ⟨e.2.1,e.2.2.1,e.1,e.2.2.2⟩)
  · rintro h ⟨x,y⟩ m
    obtain ⟨a,b,c,d⟩ := (mem_links _ _ _ _ _ _).mp m
    exact h x y ⟨c,a,b,d⟩

/-- The public groups respect exactly the cuts of the exchange graph
of any hidden basis, including the optimum. -/
theorem components_basis (b : Basis r C E B) (p : Nat → Bool) :
    constant p (components r C E) ↔ ∀ x y, Exchange r C E B x y → p x = p y :=
  (components_cut law C E p).trans (cut law b p).symm

end LinearMatroid.Runnable.ExchangeCuts
