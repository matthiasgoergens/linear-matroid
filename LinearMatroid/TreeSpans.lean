import LinearMatroid.TreePrices
import LinearMatroid.LaminarScreen

/-! A hidden mask for simultaneous full-span witnesses on a public tree. -/
namespace LinearMatroid.TreeSpans
open LocalOrder LaminarScreen TreePrices Classical
noncomputable section
variable {α : Type} (M : Rank α) (tree : Mask α → Prop) (time : α → Nat)

def before (S : Mask α) (k : Nat) : Mask α := fun x => S x ∧ time x < k

def covered (y : α) :=
  ∃ S, tree S ∧ S y ∧ M.r (before time S (time y)) = M.r S

def live : Mask α := fun x => ¬covered M tree time x

def mark (S : Mask α) :=
  tree S ∧ M.r (fun x => S x ∧ live M tree time x) = M.r S

variable {M tree time}
variable (xs : List α) (full : ∀ x, x ∈ xs)
include full

theorem flat {S A : Mask α} {y : α} (h : Sub A S) (hy : S y)
    (sat : M.r A = M.r S) : ¬M.r A < M.r (add y A) := by
  have m := rankMono M xs full (U := add y A) (V := S) (by
    rintro x (rfl|u)
    · exact hy
    exact h x u)
  omega

theorem absorbed {A B : Mask α}
    (h : ∀ x, B x → ¬M.r A < M.r (add x A)) :
    M.r (fun x => A x ∨ B x) = M.r A := by
  have u (ys : List α) : tally (pick M A B) ys = 0 := by
    induction ys with
    | nil => rfl
    | cons x t ih =>
      have no : ¬pick M A B x t := fun p =>
        h x p.1 (Rank.smaller (fun _ e => Or.inl e) p.2)
      simp [tally,no,ih]
  have ht := total M A B xs
  rw [u,Nat.add_zero,show pool A B xs = (fun x => A x ∨ B x) by
    funext x; simp [pool,seen,full]] at ht
  exact ht.symm

/-- If S finishes first along y's chain, its live members span S.
Any nonlive x before that finish is already spanned within S. -/
theorem earliest {y : α} {S : Mask α} {k : Nat}
    (lam : ∀ U V, tree U → tree V → ∀ x, U x → V x → Sub U V ∨ Sub V U)
    (node : tree S) (hy : S y)
    (done : M.r (before time S k) = M.r S)
    (early : ∀ T, tree T → T y → ∀ j, M.r (before time T j) = M.r T → k ≤ j) :
    mark M tree time S := by
  let L : Mask α := fun x => S x ∧ live M tree time x
  have redundant (x : α) (hx : S x) (lt : time x < k) (dead : ¬ live M tree time x) :
      ¬ M.r (before time S (time x)) < M.r (add x (before time S (time x))) := by
    obtain ⟨T,ht,tx,eq⟩ := Classical.byContradiction dead
    rcases lam S T node ht x hx tx with st|ts
    · exact False.elim (Nat.not_le_of_gt lt (early T ht (st y hy) _ eq))
    intro inc
    exact flat xs full (fun _ a => a.1) tx eq
      (Rank.smaller (fun z h => ⟨ts z h.1,h.2⟩) inc)
  let F := fun j x => L x ∨ before time S j x
  have bound (j : Nat) (le : j ≤ k) : M.r (F j) = M.r L := by
    induction j with
    | zero => simp [F,before]
    | succ j ih =>
      have h : ∀ x, before time S (j+1) x → ¬M.r (F j) < M.r (add x (F j)) := by
        intro x h inc
        have n : ¬L x := fun u => flat xs full (M := M) (A := F j)
          (S := F j) (fun _ a => a) (Or.inl u) rfl inc
        have v := h.2
        apply redundant x h.1 (by omega) (fun a => n ⟨h.1,a⟩)
        exact Rank.smaller (fun z a => Or.inr ⟨a.1,by have := a.2; omega⟩) inc
      have e := absorbed xs full h
      rw [show (fun x => F j x ∨ before time S (j+1) x) = F (j+1) by
        funext x; simp [F,before]; grind] at e
      exact e.trans (ih (by omega))
  have m := rankMono M xs full (U := before time S k) (V := F k) (fun _ a => Or.inr a)
  have b := bound k (Nat.le_refl k)
  exact ⟨node,Nat.le_antisymm (rankMono M xs full (fun _ h => h.1))
    (show M.r S ≤ M.r L by omega)⟩

omit full in
private theorem least {β : Type} (P : β → Prop) (f : β → Nat) (ex : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → f a ≤ f b := by
  obtain ⟨a,h⟩ := ex
  induction e : f a using Nat.strongRecOn generalizing a with
  | ind n ih =>
    by_cases b : ∃ z, P z ∧ f z < n
    · obtain ⟨z,u,v⟩ := b
      exact ih _ v z u rfl
    exact ⟨a,h,fun z u => Nat.le_of_not_lt fun v => b ⟨z,u,by omega⟩⟩

/-- Every covered label has a nearest marked ancestor, and all live
members of that ancestor are earlier, simultaneously for one live mask. -/
theorem witness {y : α}
    (lam : ∀ U V, tree U → tree V → ∀ x, U x → V x → Sub U V ∨ Sub V U)
    (c : covered M tree time y) :
    ∃ S, First (mark M tree time) (· = y) S ∧
      ∀ x, S x → live M tree time x → time x < time y := by
  obtain ⟨U,u,uy,d⟩ := c
  let P := fun b : Mask α × Nat => tree b.1 ∧ b.1 y ∧
    M.r (before time b.1 b.2) = M.r b.1
  obtain ⟨⟨V,k⟩,⟨v,vy,e⟩,m⟩ := least P Prod.snd ⟨(U,time y),u,uy,d⟩
  have mv := earliest xs full lam v vy e (fun T t ty j h => m (T,j) ⟨t,ty,h⟩)
  obtain ⟨S,⟨s,sy⟩,small⟩ := least (fun T => mark M tree time T ∧ T y)
    (fun T => sizeOfMask T xs) ⟨V,mv,vy⟩
  have first : First (mark M tree time) (· = y) S := by
    refine ⟨s,by rintro _ rfl; exact sy,?_⟩
    intro T t ty
    have a := ty y rfl
    rcases lam S T s.1 t.1 y sy a with h|h
    · exact h
    have z := exact_at (P := fun x _ => T x) (Q := fun x _ => S x) (xs := xs)
      (fun x _ _ => h x) (small T ⟨t,a⟩)
    intro x
    obtain ⟨l,r,b⟩ := List.append_of_mem (full x)
    exact (z x r ⟨l,b⟩).mpr
  refine ⟨S,first,?_⟩
  intro x hx liveX
  have xv := first.2.2 V mv (by rintro _ rfl; exact vy) x hx
  have kt : k ≤ time y := m (U,time y) ⟨u,uy,d⟩
  apply Nat.lt_of_not_ge
  intro h
  apply liveX
  refine ⟨V,v,xv,Nat.le_antisymm (rankMono M xs full (fun _ a => a.1)) ?_⟩
  rw [← e]
  exact rankMono M xs full (fun _ a => ⟨a.1,Nat.lt_of_lt_of_le a.2 (by omega)⟩)

/-- Any completion of the tree comparisons can win at most rank Z
covered labels. Q lists labels expensive first. -/
theorem transfer {Z : Mask α}
    (lam : ∀ U V, tree U → tree V → ∀ x, U x → V x → Sub U V ∨ Sub V U)
    (cert : ∀ y t, (∃ a, xs = a ++ y::t) → covered M tree time y → ¬Z y →
      ∀ S, First (mark M tree time) (· = y) S →
      ∀ x, S x → live M tree time x → ¬Z x → x ∈ t) :
    tally (fun y t => covered M tree time y ∧ takeItem M allItems y t) xs ≤ M.r Z := by
  let D := fun y t => covered M tree time y ∧ takeItem M allItems y t
  have aux (ys : List α) (tail : ∃ a, xs = a ++ ys) :
      tally D ys + tally (pick M Z allItems) ys ≤ tally (takeItem M allItems) ys := by
    induction ys with
    | nil => simp [tally]
    | cons y t ih =>
      obtain ⟨a,e⟩ := tail
      specialize ih ⟨a ++ [y],by simp [e]⟩
      have yes (p : pick M Z allItems y t) : takeItem M allItems y t ∧ ¬D y t := by
        refine ⟨⟨trivial,Rank.smaller (fun _ h => Or.inr h) p.2⟩,?_⟩
        intro d
        have nz : ¬Z y := fun z => flat xs full (M := M) (S := pool Z allItems t)
          (fun _ h => h) (Or.inl z) rfl p.2
        obtain ⟨S,s,_⟩ := witness xs full lam d.1
        apply flat xs full (fun _ h => h.1) (s.2.1 y rfl) s.1.2
        apply Rank.smaller _ p.2
        intro x h
        by_cases zx : Z x
        · exact Or.inl zx
        exact Or.inr ⟨cert y t ⟨a,e⟩ d.1 nz S s x h.1 h.2 zx,trivial⟩
      have dwin : D y t → takeItem M allItems y t := And.right
      rw [tally,tally,tally]
      grind
  have a := aux xs ⟨[],rfl⟩
  have b := total M Z allItems xs
  rw [show pool Z allItems xs = allItems by funext x; simp [pool,seen,full,allItems]] at b
  rw [greedy_rank,show seen allItems xs = allItems by funext x; simp [seen,full]] at a
  change tally D xs ≤ _
  omega

end
end LinearMatroid.TreeSpans
