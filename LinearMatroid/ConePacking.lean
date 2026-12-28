import Std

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
