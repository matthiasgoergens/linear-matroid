import LinearMatroid.Barrier
import LinearMatroid.SwapComponents
import LinearMatroid.LocalOrder

/-! The two local solves and the defect invariant in IDEAL_BLOCKS.md.
Lists are most expensive first. -/
namespace LinearMatroid.IdealBlocks
open Classical LocalOrder SwapComponents
noncomputable section
variable {α : Type} {M N : Rank α} {A U S L F : Mask α}
  {p : α → α → Prop} {k : Nat}

def Bound (M : Rank α) (p : α → α → Prop) (k : Nat) :=
  ∀ I J, ideal p I → ideal p J →
    M.r I + M.r J ≤ M.r (cap I J) + M.r (cup I J) + k

theorem sandwich {x : α} {t : List α} {B : Mask α} (xs : S x)
    (lo : Sub (pool A S t) B) (hi : Sub B (pool U S t)) :
    (pick M U S x t → M.r B < M.r (add x B)) ∧
    (M.r B < M.r (add x B) → pick M A S x t) :=
  ⟨fun h => Rank.smaller hi h.2, fun h => ⟨xs, Rank.smaller lo h⟩⟩

theorem disagreements (h : Sub A U) (xs : List α) :
    tally (fun x t => pick M A S x t ∧ ¬ pick M U S x t) xs +
      tally (pick M U S) xs = tally (pick M A S) xs := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    have sub : pick M U S x t → pick M A S x t :=
      fun q => ⟨q.1,Rank.smaller (fun y u => Or.imp (h y) id u) q.2⟩
    simp only [tally]
    split <;> split <;> split <;> first | omega | grind

theorem survivorsOfDefect (h : Sub A U)
    (hd : M.r (cup A S) + M.r U ≤ M.r A + M.r (cup U S) + k)
    (xs : List α) (full : ∀ x, S x → x ∈ xs) :
    tally (fun x t => pick M A S x t ∧ ¬ pick M U S x t) xs ≤ k := by
  have e : ∀ C, pool C S xs = cup C S := by
    intro C; funext x; simp only [pool,seen,cup]; grind
  have l := total M A S xs
  have r := total M U S xs
  rw [e] at l r
  have := disagreements (M := M) (S := S) h xs
  omega

theorem survivors (hk : Bound M p k) (h : Sub A U) (dis : ∀ x, S x → ¬ U x)
    (a : ideal p (cup A S)) (u : ideal p U)
    (xs : List α) (full : ∀ x, S x → x ∈ xs) :
    tally (fun x t => pick M A S x t ∧ ¬ pick M U S x t) xs ≤ k := by
  have f : cap (cup A S) U = A := by
    funext x; unfold cap cup; specialize h x; grind
  have g : cup (cup A S) U = cup U S := by
    funext x; unfold cup; specialize h x; grind
  have d := hk _ _ a u
  rw [f,g] at d
  exact survivorsOfDefect h d xs full

def traceOrder (p : α → α → Prop) (L : Mask α) (x y : α) :=
  L x ∧ L y ∧ p x y

theorem liftIdeal (tr : ∀ x y z, p x y → p y z → p x z)
    (i : ideal (traceOrder p L) S) :
    ∃ I, ideal p I ∧ cap I L = cap S L := by
  refine ⟨fun x => (S x ∧ L x) ∨ ∃ y, S y ∧ L y ∧ p x y, ?_, ?_⟩
  · intro x y xy hy
    rcases hy with h | ⟨z,s,l,yz⟩
    · exact Or.inr ⟨y,h.1,h.2,xy⟩
    · exact Or.inr ⟨z,s,l,tr x y z xy yz⟩
  · funext x; apply propext
    constructor
    · rintro ⟨h,l⟩
      rcases h with h | ⟨y,s,r,xy⟩
      · exact h
      · exact ⟨i x y ⟨l,r,xy⟩ s,l⟩
    · exact fun h => ⟨Or.inl h,h.2⟩

theorem modular (F I J : Mask α) (xs : List α) :
    sizeOfMask (cap I F) xs + sizeOfMask (cap J F) xs =
    sizeOfMask (cap (cap I J) F) xs + sizeOfMask (cap (cup I J) F) xs := by
  unfold sizeOfMask
  induction xs with
  | nil => rfl
  | cons x t ih =>
    simp only [tally,cap,cup] at *
    by_cases i : I x <;> by_cases j : J x <;> by_cases f : F x <;>
      simp only [i,j,f] <;> grind

/-- A prefix witness contains the retired winners and the live greedy bits. -/
theorem prefixRank (xs : List α) (I : Mask α)
    (full : ∀ x, x ∈ xs)
    (bits : ∀ x t, (x::t).IsSuffix xs →
      (takeItem M I x t ↔ cap I F x ∨ takeItem N (cap I L) x t) ∧ (F x → ¬ L x)) :
    M.r I = N.r (cap I L) + sizeOfMask (cap I F) xs := by
  have a : ∀ B : Mask α, tally (takeItem M B) xs = M.r B := by
    intro B; rw [greedy_rank]; congr 1; funext x; simp [seen,full]
  have b : tally (takeItem N (cap I L)) xs = N.r (cap I L) := by
    rw [greedy_rank]; congr 1; funext x; simp [seen,full]
  rw [← a,← b]
  clear a b full
  unfold sizeOfMask
  induction xs with
  | nil => rfl
  | cons x t ih =>
    have q := bits x t (List.suffix_refl _)
    specialize ih (fun y s hs => bits y s (hs.trans (List.suffix_cons _ _)))
    have no : cap I F x → ¬ takeItem N (cap I L) x t := fun f g => q.2 f.2 g.1.2
    simp only [tally,q.1]
    grind

/-- N is represented on the same type with non-live labels as loops. -/
theorem project (hk : Bound M p k) (tr : ∀ x y z, p x y → p y z → p x z)
    (xs : List α) (loops : ∀ I, N.r I = N.r (cap I L))
    (rank : ∀ I, ideal p I → M.r I = N.r (cap I L) + sizeOfMask (cap I F) xs) :
    Bound N (traceOrder p L) k := by
  intro S T s t
  obtain ⟨I,i,ei⟩ := liftIdeal tr s
  obtain ⟨J,j,ej⟩ := liftIdeal tr t
  have c : cap (cap I J) L = cap (cap S T) L := by
    funext x; have := congrFun ei x; have := congrFun ej x
    unfold cap at *; grind
  have d : cap (cup I J) L = cap (cup S T) L := by
    funext x; have := congrFun ei x; have := congrFun ej x
    unfold cap cup at *; grind
  have q := hk I J i j
  rw [rank I i, rank J j, rank _ (idealsCap i j), rank _ (idealsCup i j),
      ei,ej,c,d] at q
  rw [loops S,loops T,loops (cap S T),loops (cup S T)]
  have := modular F I J xs
  omega

theorem retire (hk : Bound M p k) (tr : ∀ x y z, p x y → p y z → p x z)
    (xs : List α) (full : ∀ x, x ∈ xs) (loops : ∀ I, N.r I = N.r (cap I L))
    (witness : ∀ I, ideal p I → ∃ ys, List.Perm ys xs ∧
      ∀ x t, (x::t).IsSuffix ys →
        (takeItem M I x t ↔ cap I F x ∨ takeItem N (cap I L) x t) ∧ (F x → ¬ L x)) :
    Bound N (traceOrder p L) k := by
  apply project (F := F) hk tr xs loops
  intro I i
  obtain ⟨ys,perm,bits⟩ := witness I i
  rw [prefixRank ys I (fun x => perm.mem_iff.mpr (full x)) bits,mask_perm _ perm]

def Width (p : α → α → Prop) (b : Nat) :=
  ∀ (m : Nat) (x y : Fin m → α), (∀ i, p (x i) (y i)) →
    (∀ i j, i < j → ¬ p (x j) (y i)) → m ≤ b

/-- p and q are directional crossing relations before and after closure.
The outer relations are path fragments and may include identities. -/
theorem width {b : Nat} {q left right : α → α → Prop} (w : Width p b)
    (factor : ∀ x y, q x y → ∃ a c, left x a ∧ p a c ∧ right c y)
    (compose : ∀ x a c y, left x a → p a c → right c y → q x y) :
    Width q b := by
  intro m x y diag missing
  have h := fun i => factor _ _ (diag i)
  let a := fun i => (h i).choose
  let c := fun i => (h i).choose_spec.choose
  have e : ∀ i, left (x i) (a i) ∧ p (a i) (c i) ∧ right (c i) (y i) :=
    fun i => (h i).choose_spec.choose_spec
  exact w m a c (fun i => (e i).2.1) fun i j ij bad =>
    missing i j ij (compose _ _ _ _ (e j).1 bad (e i).2.2)
end
end LinearMatroid.IdealBlocks
