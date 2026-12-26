import LinearMatroid.AdjacentBudget

/-! Simultaneous swaps with different lower and upper prefix certificates.
Extra predecessors can be admitted all the way to a hyperplane. -/
namespace LinearMatroid.PivotWindows
open Freeze AdjacentBudget DotCells InversionMatch
variable {α : Type} {M B : Rank α} {q : Order α}
variable {I J Z U : Mask α}

structure Window (α : Type) where
  x : α
  y : α
  lo : Mask α
  hi : Mask α
  side : Mask α

def through (a : Window α) := add a.x (add a.y a.lo)

structure Valid (M : Rank α) (S : Supports B q) (I U : Mask α) (a : Window α) : Prop where
  fits : Sub a.lo a.hi
  clean : Sub (through a) U
  sensitive : up M (join a.hi I) a.x
  blocked : ¬ up M (add a.y (join a.lo I)) a.x
  winner : win B q a.y
  left : a.side a.y
  right : ¬ a.side a.x
  localSupport : ∀ z, a.hi z ∨ z = a.x → ∀ b, S.s z b →
    a.lo b ∨ b = z ∨ (a.side b ↔ a.side z)

variable (xs : List α) (full : ∀ x, x ∈ xs)
include xs full

theorem unchanged {S : Supports B q} {a : Window α} (v : Valid M S I U a)
    {T : Mask α} (lo : Sub a.lo T) (hi : Sub T a.hi) :
    up B T a.x ↔ up B (add a.y T) a.x := by
  refine ⟨fun h => ?_, Rank.smaller (fun _ => Or.inr)⟩
  apply Classical.byContradiction
  intro hn
  have eq : add a.y (add a.x T) = add a.x (add a.y T) := by
    funext b; simp [add,or_left_comm]
  unfold up at *
  have := B.step a.y T
  have := B.step a.y (add a.x T)
  rw [eq] at this
  apply v.right
  apply parallelCell xs full S a.side T (x := a.y) (y := a.x) _ v.winner
    (by omega) (by rw [eq]; omega) v.left
  intro z hz b hb
  rcases v.localSupport z (hz.imp_left (hi z)) b hb with h|rfl|e
  · exact .inl (lo _ h)
  · exact .inr Iff.rfl
  · exact .inr e

omit xs full in
theorem switchAt {S : Supports B q} {a : Window α} (v : Valid M S I U a)
    (iz : Sub I Z) (jz : Sub J Z) {T : Mask α} (lo : Sub a.lo T) (hi : Sub T a.hi)
    (fixed : up M (join T J) a.x ↔ up M (add a.y (join T J)) a.x) :
    Switch M Z T a.x a.y (join T I) (join T J) := by
  refine ⟨fun _ => Or.inl, fun z h => h.imp_right (iz z),
    fun _ => Or.inl, fun z h => h.imp_right (jz z), ?_, ?_, fixed⟩
  · exact Rank.smaller (fun z h => h.imp_left (hi z)) v.sensitive
  · exact fun h => v.blocked (Rank.smaller (fun z u =>
      u.imp_right (fun t => t.imp_left (lo z))) h)

def compatible (a b : Window α) := Sub (through a) b.hi

theorem assemble {S : Supports B q} (iz : Sub I Z) (jz : Sub J Z)
    (clean : ∀ x, U x → ¬ Z x)
    (lift : ∀ T, Sub T U → ∀ x, U x → (up B T x ↔ up M (join T J) x))
    (ls : List (Window α)) (ok : ∀ a ∈ ls, Valid M S I U a)
    (pairs : ls.Pairwise compatible) (W : Mask α) (wu : Sub W U)
    (safe : ∀ a ∈ ls, Sub W a.hi) : Chain M Z W ls.length := by
  induction ls generalizing W with
  | nil => exact .done (fun x h => clean x (wu x h))
  | cons a tail ih =>
    have v := ok a List.mem_cons_self
    obtain ⟨heads,rest⟩ := List.pairwise_cons.mp pairs
    let T := join W a.lo
    have lo : Sub a.lo T := fun _ => Or.inr
    have hi : Sub T a.hi := fun x h =>
      h.elim (safe a List.mem_cons_self x) (v.fits x)
    have tu : Sub T U := fun x h => h.elim (wu x) (fun t =>
      v.clean x (.inr (.inr t)))
    have xu := v.clean a.x (.inl rfl)
    have yu := v.clean a.y (.inr (.inl rfl))
    have yu' : Sub (add a.y T) U := by
      intro z h; rcases h with rfl | h
      · exact yu
      exact tu z h
    have eq := unchanged xs full v lo hi
    rw [lift T tu a.x xu, lift _ yu' a.x xu,
      show join (add a.y T) J = add a.y (join T J) by
        funext z; simp [join,add,or_assoc]] at eq
    apply Chain.step (show Sub W T from fun _ => Or.inl) (switchAt v iz jz lo hi eq)
    apply ih (fun b h => ok b (List.mem_cons_of_mem _ h)) rest
    · intro z h; rcases h with rfl | h
      · exact xu
      exact yu' z h
    · intro b hb z h
      have e := heads b hb z
      have f := safe b (List.mem_cons_of_mem _ hb) z
      simp only [compatible,through,T,join,add] at *
      grind

theorem bound {S : Supports B q} (iz : Sub I Z) (jz : Sub J Z)
    (clean : ∀ x, U x → ¬ Z x)
    (lift : ∀ T, Sub T U → ∀ x, U x → (up B T x ↔ up M (join T J) x))
    (ls : List (Window α)) (ok : ∀ a ∈ ls, Valid M S I U a)
    (pairs : ls.Pairwise compatible) :
    ls.length + M.r (fun _ => True) ≤ M.r Z + M.r (fun x => ¬ Z x) :=
  AdjacentBudget.bound xs full (assemble xs full iz jz clean lift ls ok pairs
    (fun _ => False) (fun _ h => h.elim) (fun _ _ _ h => h.elim))
end LinearMatroid.PivotWindows
