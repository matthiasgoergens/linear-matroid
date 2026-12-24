import LinearMatroid.Freeze

/-! Two completions of the same transcript. Each window consists of
two lists whose relative order can be reversed as a unit. Lists run
from expensive to cheap. -/
namespace LinearMatroid.WindowLoss
open Classical
noncomputable section
variable {α : Type}

def run (swap : Bool) : List (List α × List α) → List α
  | [] => []
  | (a,b)::ws => (if swap then b ++ a else a ++ b) ++ run swap ws

def val (M : Rank α) (xs : List α) := M.r (seen allItems xs)

def cost (M : Rank α) : List (List α × List α) → Nat
  | [] => 0
  | (a,b)::ws =>
    let t := run false ws
    (val M (a ++ t) + val M (b ++ t) - (val M (a ++ b ++ t) + val M t)) + cost M ws

def loss (M : Rank α) (P : Mask α) (xs : List α) :=
  tally (fun x t => takeItem M allItems x t ∧ ¬ P x) xs

theorem same (ws : List (List α × List α)) (x : α) :
    x ∈ run true ws ↔ x ∈ run false ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => cases w; simp [run,ih]; grind

theorem segment (M : Rank α) (P : Mask α) (a t : List α) :
    loss M P t ≤ loss M P (a ++ t) ∧
    val M (a ++ t) + loss M P t ≤ val M t + sizeOfMask P a + loss M P (a ++ t) := by
  unfold val loss sizeOfMask
  rw [← greedy_rank, ← greedy_rank]
  induction a with
  | nil => simp [tally]
  | cons x a ih =>
    simp only [List.cons_append,tally]
    grind

theorem sizes (P : Mask α) (a b : List α) :
    sizeOfMask P (a ++ b) = sizeOfMask P a + sizeOfMask P b := by
  unfold sizeOfMask
  induction a <;> simp_all [tally,Nat.add_assoc]

theorem lower (M : Rank α) (P : Mask α) (ws : List (List α × List α)) :
    cost M ws + val M (run false ws) ≤
      loss M P (run false ws) + loss M P (run true ws) + sizeOfMask P (run false ws) := by
  induction ws with
  | nil =>
    have e : seen (α := α) allItems [] = fun _ => False := by funext x; simp [seen]
    simp [run,cost,val,e,M.zero]
  | cons w ws ih =>
    obtain ⟨a,b⟩ := w
    let t := run false ws
    let u := run true ws
    have eq (s : List α) : val M (s ++ u) = val M (s ++ t) := by
      unfold val
      rw [show seen allItems (s ++ u) = seen allItems (s ++ t) by
        funext x; simp [seen,u,t,same]]
    have e : val M u = val M t := by simpa using eq []
    have l := (segment M P b t).2
    have r := (segment M P a u).2
    rw [eq,e] at r
    have x := (segment M P a (b ++ t)).1
    have y := (segment M P b (a ++ u)).1
    simp only [run,cost,Bool.false_eq_true,ite_false,ite_true,List.append_assoc,sizes]
    change cost M ws + val M t ≤ loss M P t + loss M P u + sizeOfMask P t at ih
    have sm : val M (a ++ (b ++ t)) + val M t ≤ val M (a ++ t) + val M (b ++ t) := by
      have inc : Sub (seen allItems t) (seen allItems (b ++ t)) :=
        fun z h => ⟨List.mem_append_right _ h.1,h.2⟩
      have m := Freeze.marginal M inc allItems a
      have add (s : List α) : val M s + tally (LocalOrder.pick M (seen allItems s) allItems) a =
          val M (a ++ s) := by
        unfold val
        rw [LocalOrder.total,show LocalOrder.pool (seen allItems s) allItems a =
          seen allItems (a ++ s) by funext z; simp [LocalOrder.pool,seen,allItems,or_comm]]
      have := add t
      have := add (b ++ t)
      omega
    dsimp [t,u] at ih l r x y sm
    omega

theorem equal_size (M : Rank α) (P : Mask α) (ws : List (List α × List α))
    (fits : sizeOfMask P (run false ws) = val M (run false ws)) :
    cost M ws ≤ loss M P (run false ws) + loss M P (run true ws) := by
  have := lower M P ws
  omega

end
end LinearMatroid.WindowLoss
