import LinearMatroid.ProjectedShore
import LinearMatroid.SwapQueries

/-! A common pivot after tying selected outside labels to their prerequisites. -/
namespace LinearMatroid.ShoreAnchors
open SwapComponents ProjectedShore
variable {α : Type} {M : Rank α} {P : α → α → Prop}
  {S J W : Mask α} {x w : α}

/-- A losing context remains losing if all its cover labels are retained. -/
theorem propagate (irr : ∀ z, ¬ P z z) (xs : List α) (ord : order P xs)
    (full : ∀ z, z ∈ xs) (cov : FreeShore.covers M P W) (out : ¬ W x)
    (i : ideal P J) (a : avail P J x) (j : ideal P S) (b : avail P S x)
    (sub : ∀ z, W z → J z → S z) (lose : ¬ M.r J < M.r (add x J)) :
    ¬ M.r S < M.r (add x S) := by
  intro win
  have c : avail P (cap J S) x :=
    ⟨fun h => a.1 h.1, fun z h => ⟨a.2 z h,b.2 z h⟩⟩
  have h := local_decision irr xs ord full x J (cap J S) i a (idealsCap i j) c
    (fun z e => ⟨fun hz => ⟨hz,sub z ((cov _ _ e).resolve_left out) hz⟩,fun hz => hz.1⟩)
  exact lose (h.mpr (Rank.smaller (fun _ hz => hz.2) win))

def prepare (P : α → α → Prop) (S : Mask α) (w : α) : Mask α :=
  fun z => S z ∨ P z w

/-- S is the greatest tight lift just before the pivot. J is a losing
prefix inside the next lift. Insert the pivot's prerequisites in S. -/
theorem pivot (irr : ∀ z, ¬ P z z) (tr : ∀ a b c, P a b → P b c → P a c)
    (xs : List α) (ord : order P xs) (full : ∀ z, z ∈ xs)
    (cov : FreeShore.covers M P W) (out : ¬ W x)
    (i : ideal P J) (a : avail P J x) (j : ideal P S) (b : avail P S x)
    (sub : ∀ z, W z → J z → z = w ∨ S z)
    (lose : ¬ M.r J < M.r (add x J)) (live : M.r S < M.r (add x S)) :
    ideal P (prepare P S w) ∧ avail P (prepare P S w) x ∧
    drops M (prepare P S w) w x := by
  have jw : J w := by
    apply Classical.byContradiction
    intro n
    exact propagate irr xs ord full cov out i a j b
      (fun z wz hz => (sub z wz hz).resolve_left (fun e => n (e ▸ hz))) lose live
  let B := prepare P S w
  have ib : ideal P B := fun y z p h => h.imp (j _ _ p) (tr _ _ _ p)
  have ab : avail P B x :=
    ⟨fun h => h.elim b.1 (fun p => a.1 (i _ _ p jw)),fun z p => Or.inl (b.2 z p)⟩
  have eq : ∀ z, edge M P x z → (S z ↔ B z) := by
    intro z e
    refine ⟨Or.inl, fun h => h.elim id (fun p => ?_)⟩
    exact (sub z ((cov _ _ e).resolve_left out) (i _ _ p jw)).resolve_left
      (fun d => irr w (d ▸ p))
  have live' := (local_decision irr xs ord full x S B j b ib ab eq).mp live
  have ik : ideal P (add w B) := by
    intro y z p h
    exact Or.inr (h.elim (fun e => Or.inr (e ▸ p)) (ib _ _ p))
  have ak : avail P (add w B) x :=
    ⟨fun h => h.elim (fun e => a.1 (e.symm ▸ jw)) ab.1,fun z p => Or.inr (ab.2 z p)⟩
  have l := propagate irr xs ord full cov out i a ik ak
    (fun z wz hz => (sub z wz hz).imp_right Or.inl) lose
  exact ⟨ib,ab,live',Nat.le_antisymm (Nat.le_of_not_lt l) (M.step x (add w B)).1⟩

/-- If every earlier forecast loser and cover label has already entered,
any first missing predecessor would be an available forecast winner. -/
theorem ready (irr : ∀ z, ¬ P z z) (tr : ∀ a b c, P a b → P b c → P a c)
    (xs : List α) (ord : xs.Pairwise (fun a b => ¬ P b a)) (absent : ¬ S x)
    (allPred : ∀ z, P z x → ¬ S z → z ∈ xs)
    (v : Mask α) (forced : ∀ z, P z x → ¬ S z → v z)
    (closed : ∀ z, P z x → v z → avail P S z → False) :
    avail P S x := by
  refine ⟨absent, ?_⟩
  induction xs with
  | nil =>
    intro z p
    exact Classical.byContradiction fun n => List.not_mem_nil (allPred z p n)
  | cons y ys ih =>
    obtain ⟨h,t⟩ := List.pairwise_cons.mp ord
    apply ih t
    intro z p n
    rcases List.mem_cons.mp (allPred z p n) with e|mem
    · subst z
      apply False.elim
      apply closed y p (forced y p n)
      refine ⟨n, fun u q => Classical.byContradiction fun nu => ?_⟩
      rcases List.mem_cons.mp (allPred u (tr _ _ _ q p) nu) with d|m
      · exact irr y (d ▸ q)
      · exact h _ m q
    · exact mem

end LinearMatroid.ShoreAnchors
