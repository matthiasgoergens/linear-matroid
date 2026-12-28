import LinearMatroid.FractionalClaims

/-! Packing in the original order controls piercing in the enriched order. -/
namespace LinearMatroid.ConePacking
open Classical
variable {V : Type}

private theorem greatest (P : V → V → Prop)
    (tr : ∀ a b c, P a b → P b c → P a c) (C : V → Prop)
    (total : ∀ a b, C a → C b → P a b ∨ P b a)
    (l : List V) (v : V) (cv : C v) :
    ∃ a, C a ∧ P v a ∧ ∀ b ∈ l, C b → P b a := by
  induction l generalizing v with
  | nil => exact ⟨v,cv,(total v v cv cv).elim id id,by simp⟩
  | cons w ws ih =>
    by_cases h : C w ∧ P v w
    · obtain ⟨a,c,e,m⟩ := ih w h.1
      exact ⟨a,c,tr _ _ _ h.2 e,by simp [e]; exact m⟩
    obtain ⟨a,c,e,m⟩ := ih v cv
    refine ⟨a,c,e,?_⟩
    intro b mb cb
    rcases List.mem_cons.mp mb with rfl|t
    · exact tr _ _ _ ((total v b cv cb).resolve_left (fun u => h ⟨cb,u⟩)) e
    exact m b t cb

/-- R is original reachability restricted to the available columns.
At level h z, A and B are the two image maps. Undefined images
may be filled arbitrarily, provided near holds on candidates. -/
theorem nominee (l : List V) (full : ∀ v, v ∈ l)
    (P R : V → V → Prop) (Y : V → Prop)
    (tr : ∀ a b c, P a b → P b c → P a c)
    (c : V → V → Nat) (h : V → Nat)
    (real : ∀ z y, R z y → Y y)
    (bound : ∀ z y, R z y → c z y ≤ h z)
    (attain : ∀ z y, R z y → ∃ t, R z t ∧ c z t = h z)
    (z y₀ : V) (seed : R z y₀)
    (A B : V → V)
    (bridge : ∀ w y, R w y → h z ≤ c w y →
      P w (A w) ∧ P (A w) y ∧ P w (B y) ∧ P (B y) y) :
    let C := fun a => ∃ w y, R z y ∧ R w y ∧ h z ≤ h w ∧
      ((c w y ≤ h z ∧ a = A w) ∨ (h z ≤ c w y ∧ a = B y))
    (∀ a b, C a → C b → P a b ∨ P b a) →
    ∃ q, (∃ t, Y t ∧ P q t) ∧
      ∀ w, h z ≤ h w → ∀ y, R z y → R w y → P w q := by
  intro C near
  have init : C (A z) := ⟨z,y₀,seed,seed,Nat.le_refl _,Or.inl ⟨bound _ _ seed,rfl⟩⟩
  obtain ⟨q,cq,_,m⟩ := greatest P tr C near l _ init
  refine ⟨q,?_,?_⟩
  · obtain ⟨w,y,_,s,le,e⟩ := cq
    rcases e with ⟨_,rfl⟩|⟨hi,rfl⟩
    · obtain ⟨t,r,d⟩ := attain _ _ s
      exact ⟨t,real _ _ r,(bridge _ _ r (by omega)).2.1⟩
    exact ⟨y,real _ _ s,(bridge _ _ s hi).2.2.2⟩
  intro w le y r s
  rcases Nat.le_total (c w y) (h z) with lo|hi
  · obtain ⟨t,b,d⟩ := attain _ _ s
    exact tr _ _ _ (bridge _ _ b (by omega)).1
      (m _ (full _) ⟨w,y,r,s,le,Or.inl ⟨lo,rfl⟩⟩)
  exact tr _ _ _ (bridge _ _ s hi).2.2.1
    (m _ (full _) ⟨w,y,r,s,le,Or.inr ⟨hi,rfl⟩⟩)

def disjoint (R : V → V → Prop) (a b : V) := ∀ y, R a y → ¬R b y

/-- Process rows by increasing last level. One representative per
chosen row covers every skipped neighbour. -/
theorem pierce (R P : V → V → Prop) (h : V → Nat) (q : V → V)
    (rows : List V) (sorted : rows.Pairwise (fun a b => h a ≤ h b))
    (nonempty : ∀ z ∈ rows, ∃ y, R z y)
    (hit : ∀ z ∈ rows, ∀ w ∈ rows, h z ≤ h w → ∀ y, R z y → R w y → P w (q z)) :
    ∃ s : List V, s ⊆ rows ∧ s.Pairwise (disjoint R) ∧
      ∀ w ∈ rows, ∃ z ∈ s, P w (q z) := by
  suffices ∀ n, rows.length = n → ∃ s : List V, s ⊆ rows ∧ s.Pairwise (disjoint R) ∧
      ∀ w ∈ rows, ∃ z ∈ s, P w (q z) from this _ rfl
  intro n
  induction n using Nat.strongRecOn generalizing rows with
  | ind n ih =>
    intro eq
    cases rows with
    | nil => exact ⟨[],by simp⟩
    | cons z zs =>
      let rest := zs.filter fun w => decide (disjoint R z w)
      have sub : rest ⊆ z::zs := fun w m => .tail _ (List.mem_filter.mp m).1
      have lt : rest.length < n := by
        have a : rest.length ≤ zs.length := List.length_filter_le _ _
        simp only [List.length_cons] at eq
        omega
      obtain ⟨le,tail⟩ := List.pairwise_cons.mp sorted
      obtain ⟨s,ss,d,c⟩ := ih _ lt rest (tail.filter _)
        (fun w m => nonempty w (sub m)) (fun a u b v => hit a (sub u) b (sub v)) rfl
      refine ⟨z::s,?_,List.pairwise_cons.mpr ⟨?_,d⟩,?_⟩
      · intro w m
        exact (List.mem_cons.mp m).elim (fun e => List.mem_cons.mpr (Or.inl e)) (fun e => sub (ss e))
      · exact fun w m => of_decide_eq_true (List.mem_filter.mp (ss m)).2
      intro w m
      by_cases e : disjoint R z w
      · have ne : w ≠ z := by
          intro a; subst w
          obtain ⟨y,r⟩ := nonempty z m
          exact e y r r
        obtain ⟨u,t,g⟩ := c w (List.mem_filter.mpr
          ⟨(List.mem_cons.mp m).resolve_left ne,decide_eq_true e⟩)
        exact ⟨u,.tail _ t,g⟩
      have ex : ∃ y, R z y ∧ R w y := Classical.byContradiction fun f =>
        e (fun y a b => f ⟨y,a,b⟩)
      obtain ⟨y,u,v⟩ := ex
      have b : h z ≤ h w := (List.mem_cons.mp m).elim (fun t => by simp [t]) (le w)
      exact ⟨z,.head _,hit z (.head _) w m b y u v⟩

end LinearMatroid.ConePacking

namespace LinearMatroid.ConePacking
open Classical ChainClaims
noncomputable section
variable {V : Type}

/-- In a replicated family with bounded outgoing mass, some row
also has incoming mass at most that bound. -/
private theorem light (s : List V) (D : V → V → Prop) (k : Nat)
    (ne : s ≠ []) (cap : ∀ a ∈ s, count s (D a) ≤ k) :
    ∃ a ∈ s, count s (fun b => D b a) ≤ k := by
  apply Classical.byContradiction
  intro fail
  have aux (l : List V) (sub : l ⊆ s) :
      (l.map fun a => count s (D a)).sum + l.length ≤
      (l.map fun a => count s (fun b => D b a)).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have m := sub (.head _)
      have := ih (fun b h => sub (.tail _ h))
      have := cap a m
      have : ¬ count s (fun b => D b a) ≤ k := fun e => fail ⟨a,m,e⟩
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have e := aux s (fun _ h => h)
  rw [FractionalClaims.transpose s s D] at e
  have : 0 < s.length := List.length_pos_iff.mpr ne
  omega

/-- Integer copies of a fractional packing. D a b means that a's
representatives hit b. Every original intersection is charged to at
least one direction. -/
theorem unionPacking (s : List V) (D I : V → V → Prop) (k : Nat)
    (self : ∀ a ∈ s, I a a)
    (direct : ∀ a ∈ s, ∀ b ∈ s, I a b → D a b ∨ D b a)
    (cap : ∀ a ∈ s, count s (D a) ≤ k) :
    ∃ t : List V, t ⊆ s ∧ t.Pairwise (fun a b => ¬I a b) ∧
      s.length ≤ 2*k*t.length := by
  suffices ∀ n, s.length = n →
      ∃ t : List V, t ⊆ s ∧ t.Pairwise (fun a b => ¬I a b) ∧
        s.length ≤ 2*k*t.length from this _ rfl
  intro n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    intro eq
    by_cases em : s = []
    · exact ⟨[],by simp [em]⟩
    obtain ⟨a,m,low⟩ := light s D k em cap
    let rem := s.filter fun b => decide (¬ I a b)
    have sub : rem ⊆ s := fun b u => (List.mem_filter.mp u).1
    have split (l : List V) :
        (l.filter fun b => decide (¬I a b)).length + count l (I a) = l.length := by
      induction l with
      | nil => simp [count]
      | cons b l h =>
        unfold count at *
        by_cases e : I a b <;> simp [e] at * <;> omega
    have mass : rem.length + count s (I a) = s.length := split s
    have pos : 0 < count s (I a) := List.length_pos_iff.mpr
      (fun h => by
        have r : a ∈ s.filter (fun b => decide (I a b)) := List.mem_filter.mpr ⟨m,decide_eq_true (self a m)⟩
        rw [h] at r; contradiction)
    have small := Nat.le_trans (mono s (p := I a) (q := fun b => D a b ∨ D b a)
      (direct a m)) (join s (D a) (fun b => D b a))
    have pay := cap a m
    have rest (b : V) (u : b ∈ rem) : count rem (D b) ≤ k := by
      apply Nat.le_trans _ (cap b (sub u))
      unfold count rem
      exact (List.Sublist.filter _ List.filter_sublist).length_le
    obtain ⟨t,r,d,c⟩ := ih rem.length (by omega) rem (fun b u => self b (sub u))
      (fun b u z v => direct b (sub u) z (sub v)) rest rfl
    refine ⟨a::t,?_,List.pairwise_cons.mpr ⟨?_,d⟩,?_⟩
    · intro b u
      exact (List.mem_cons.mp u).elim (fun e => e.symm ▸ m) (fun v => sub (r v))
    · exact fun b u => of_decide_eq_true (List.mem_filter.mp (r u)).2
    rw [List.length_cons,Nat.mul_succ]
    omega

end
end LinearMatroid.ConePacking
