import LinearMatroid.MinorWalk
import LinearMatroid.ExchangeBoundary

/-! Endpoint recovery at a common reference. A region's anchor need
not have the right number of winners inside any individual atom. -/
namespace LinearMatroid.BlockWalk
open LocalOrder ExchangeBoundary
variable {α : Type}

def lowSet (B P : Mask α) : Mask α := fun y => P y ∨ ¬ B y

/-- External rows are contracted and all challengers are available.
Thus every greedy win inside P persists through every larger release. -/
theorem keep (M : Rank α) (B P V : Mask α) (sub : Sub P V)
    (x : α) (old : P x) (t : List α)
    (h : free M B (lowSet B P) x t) : free M B V x t := by
  refine ⟨sub x old,Rank.smaller ?_ h.2⟩
  intro y hy
  rcases hy with ⟨row,out⟩ | ⟨early,_⟩
  · exact .inl ⟨row, fun z => z.elim (fun p => out (sub y p)) (fun n => n row)⟩
  · by_cases a : lowSet B P y
    · exact .inr ⟨early,a⟩
    · exact .inl ⟨Classical.byContradiction (fun h => a (.inr h)),a⟩

/-- L is the lower set. D is the complement within P of the dual
lower set. A and T are internal anchor and target masks. -/
theorem agree {L D A T : Prop} (la : L → A) (ad : A → D)
    (lt : L → T) (td : T → D) (settled : ¬ (D ∧ ¬ L)) : A ↔ T := by grind

theorem internal {L D A : Prop} [Decidable L] [Decidable D] [Decidable A]
    (la : L → A) (ad : A → D) :
    (if A ∧ ¬ L then 1 else 0) + (if D ∧ ¬ A then 1 else 0) =
    (if D ∧ ¬ L then 1 else 0) := by
  split <;> split <;> split <;> grind

/-- The sizes of the two external winner sets add to the internal
gap. Include the internal mistakes made by the anchor in both solves. -/
theorem twice (p b l d a u v : Nat) (pr : l+u=b) (du : p-d+v=p-b)
    (bd : b ≤ p) (dp : d ≤ p) (left : l ≤ a) (right : a ≤ d) :
    u+v = d-l ∧ (a-l+u)+(d-a+v) = 2*(d-l) := by omega

/-- Each block attaining its finer status in a connected cluster
either occurs everywhere in the cluster, or appeared across a changed
edge. A Boolean path between two states detects that edge. -/
theorem transition (present : Nat → Prop) (t : Nat)
    (a : present 0) (b : ¬present t) :
    ∃ i, i < t ∧ present i ∧ ¬present (i+1) := by
  induction t with
  | zero => exact False.elim (b a)
  | succ t ih =>
    by_cases p : present t
    · exact ⟨t,by omega,p,b⟩
    obtain ⟨i,lt,x,y⟩ := ih p
    exact ⟨i,by omega,x,y⟩

/-- Actual central transitions in any connected edge cluster.
When more than one centre is included the cluster contains an
entire arm for each. A lone centre can instead bill its own edge. -/
theorem arms (ws : List Nat) (size : Nat)
    (paths : 2 ≤ ws.length → ws.sum ≤ size) :
    ws.sum ≤ size ∨ ∃ w ∈ ws, ws = [w] := by
  match ws with
  | [] => exact .inl (Nat.zero_le _)
  | [a] => exact .inr ⟨a,by simp,rfl⟩
  | a::b::cs => exact .inl (paths (by simp))

end LinearMatroid.BlockWalk
