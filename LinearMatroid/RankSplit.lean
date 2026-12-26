import LinearMatroid.Freeze

/-! Concatenate orders on two children. In the first child the parent
can only gain winners, in the second it can only lose them. -/
namespace LinearMatroid.RankSplit
open Classical LocalOrder Freeze
noncomputable section
variable {α : Type} (M : Rank α)
def common (A B : Mask α) :=
  tally (fun x t => pick M A allItems x t ∧ pick M B allItems x t)

theorem append (A B : Mask α) (u v : List α) :
    common M A B (v ++ u) = common M A B u +
      common M (pool A allItems u) (pool B allItems u) v := by
  induction v with
  | nil => simp [common,tally]
  | cons x t ih =>
    have eq (D : Mask α) :
        pick M D allItems x (t ++ u) = pick M (pool D allItems u) allItems x t := by
      have h : pool D allItems (t ++ u) = pool (pool D allItems u) allItems t := by
        funext y
        simp only [pool,seen,allItems,List.mem_append]
        grind
      simp only [pick,h]
    unfold common at *
    rw [List.cons_append,tally,ih,tally,eq,eq,Nat.add_left_comm]

theorem early {A B C D : Mask α} (ac : Sub A C) (bd : Sub B D) (u : List α) :
    common M A B u + tally (pick M C allItems) u + tally (pick M D allItems) u ≤
    common M C D u + tally (pick M A allItems) u + tally (pick M B allItems) u := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have inc {F G : Mask α} (s : Sub F G) (p : pick M G allItems x t) :
        pick M F allItems x t :=
      ⟨trivial,Rank.smaller (fun _ h => h.imp_left (s _)) p.2⟩
    have a := inc ac
    have b := inc bd
    simp only [common,tally] at *
    grind

theorem late {A B C D : Mask α} (ac : Sub A C) (bd : Sub B D) (v : List α) :
    common M C D v ≤ common M A B v := by
  induction v with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have inc {F G : Mask α} (s : Sub F G) (p : pick M G allItems x t) :
        pick M F allItems x t :=
      ⟨trivial,Rank.smaller (fun _ h => h.imp_left (s _)) p.2⟩
    have a := inc ac
    have b := inc bd
    simp only [common,tally] at *
    grind

/-- A,B are the parent contractions. C,D fix the later child's
respective basis labels, E,F fix the earlier child's basis labels. -/
theorem split (A B C D E F : Mask α) (u v : List α)
    (ac : Sub A C) (bd : Sub B D)
    (eu : Sub E (pool A allItems u)) (fu : Sub F (pool B allItems u))
    (rho : Nat)
    (cost : M.r (pool A allItems u) + M.r (pool B allItems u) + M.r C + M.r D =
      M.r (pool C allItems u) + M.r (pool D allItems u) + M.r A + M.r B + rho) :
    common M A B (v ++ u) ≤ common M C D u + common M E F v + rho := by
  rw [append]
  have a := early M ac bd u
  have b := late M eu fu v
  have := total M A allItems u
  have := total M B allItems u
  have := total M C allItems u
  have := total M D allItems u
  omega


def price (A B C D : Mask α) (u : List α) (rho : Nat) :=
  M.r (pool A allItems u) + M.r (pool B allItems u) + M.r C + M.r D =
    M.r (pool C allItems u) + M.r (pool D allItems u) + M.r A + M.r B + rho

/-- Node indices store the order, total leaf disagreement and total
price. Only leaf witnesses are required, with no maximality hypothesis. -/
inductive Plan : Mask α → Mask α → List α → Nat → Nat → Prop
  | leaf {A B u d} (witness : d + 2 * common M A B u ≤ u.length) :
      Plan A B u d 0
  | node {A B C D E F u v a b p q rho}
      (ac : Sub A C) (bd : Sub B D)
      (eu : Sub E (pool A allItems u)) (fu : Sub F (pool B allItems u))
      (cost : price M A B C D u rho)
      (left : Plan C D u a p) (right : Plan E F v b q) :
      Plan A B (v ++ u) (a+b) (p+q+rho)

theorem tree {A B u d p} (plan : Plan M A B u d p) :
    d + 2 * common M A B u ≤ u.length + 2*p := by
  induction plan with
  | leaf witness => simpa using witness
  | @node A B C D E F u v a b p q rho ac bd eu fu cost left right il ir =>
    have := split M A B C D E F u v ac bd eu fu _ cost
    rw [List.length_append]
    omega

theorem budget {A B u d p} (plan : Plan M A B u d p)
    (F : Mask α) (fa : Sub F A) (fb : Sub F B)
    (k : Nat) (ranks : tally (pick M A allItems) u + tally (pick M B allItems) u = u.length)
    (cap : 2 * tally (pick M F allItems) u ≤ u.length + k) :
    d ≤ k + 2*p := by
  have union (l : List α) :
      tally (pick M A allItems) l + tally (pick M B allItems) l ≤
        tally (pick M F allItems) l + common M A B l := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have inc {G : Mask α} (s : Sub F G) (h : pick M G allItems x t) :
          pick M F allItems x t :=
        ⟨trivial,Rank.smaller (fun _ e => e.imp_left (s _)) h.2⟩
      have a := inc fa
      have b := inc fb
      simp only [common,tally] at ih ⊢
      grind
  have := union u
  have := tree M plan
  omega

end
end LinearMatroid.RankSplit
