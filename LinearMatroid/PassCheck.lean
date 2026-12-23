import LinearMatroid.PacketCheck
import LinearMatroid.PacketIndices

/-! Start with the unweighted batch tree alone. Packets are outputs
of a comparison procedure. The checked assertions refer to reference
answers, which the procedure never has to compute during preparation. -/
namespace LinearMatroid.LaminarPackets
open Offline
open Forest (ids eval extend extendIds reference)

inductive Input where
  | nil
  | join (a b : Input)
  | step (a : Input) (xs : IDs) (k : Nat)

def full : Input → Forest.Tree
  | .nil => .nil
  | .join a b => .join (full a) (full b)
  | .step a xs k => extend (full a) (batch xs k)

def fits : Input → Prop
  | .nil => True
  | .join a b => fits a ∧ fits b
  | .step a xs k => fits a ∧ k ≤ eval (fun _ => true) (full a) + xs.length

def erase : PacketTree → Input
  | .nil => .nil
  | .join a b => .join (erase a) (erase b)
  | .step a b => .step (erase a) b.xs b.k

theorem erase_full (p : PacketTree) : full (erase p) = orig p := by
  induction p <;> simp_all [erase,full,orig]

theorem erase_fits (p : PacketTree) : fits (erase p) ↔ FullFits p := by
  induction p <;> simp_all [erase,fits,FullFits,erase_full]

theorem prepare_input (l : Bool) (s : Input) (K : Worlds) :
    Can K (fun J => ∃ p, erase p = s ∧ ∀ v, J v → valid l v p)
      (28*(ids (full s)).length) := by
  induction s generalizing K with
  | nil => exact .leaf ⟨.nil,rfl,fun _ _ => trivial⟩
  | join a b ia ib =>
    rw [full,ids,List.length_append,Nat.mul_add]
    apply (ia K).bind
    intro J _ q
    obtain ⟨p,e,g⟩ := q
    apply (ib J).bind (m := 0)
    intro L sub r
    obtain ⟨t,d,h⟩ := r
    exact .leaf ⟨.join p t,by simp [erase,e,d],fun v hv => ⟨g v (sub v hv),h v hv⟩⟩
  | step a xs k ih =>
    rw [full,(extendIds ..).length_eq,List.length_append,Nat.mul_add]
    apply (ih K).bind
    intro J _ q
    obtain ⟨p,e,g⟩ := q
    apply (packet_queries l J xs).bind (m := 0)
    intro L sub r
    obtain ⟨t,h⟩ := r
    exact .leaf ⟨.step p ⟨xs,k,t⟩,by simp [erase,e],fun v hv => ⟨g v (sub v hv),h v hv⟩⟩

def AtNode (l : Bool) (v : Weight) (p : PacketTree) :=
  let big := ascending v (orig p)
  let small := ascending v (samp l p)
  if l then ∀ i, ∀ h : i < big.length, ∃ j : i/12 < small.length, small[i/12] ≤ big[i]
  else ∀ i, ∀ h : i < small.length, ∃ j : 12*(i+1)-1 < big.length, big[12*(i+1)-1] ≤ small[i]

def Every (P : PacketTree → Prop) : PacketTree → Prop
  | .nil => P .nil
  | .join a b => P (.join a b) ∧ Every P a ∧ Every P b
  | .step a b => P (.step a b) ∧ Every P a

theorem every_index {l : Bool} {v : Weight} {p : PacketTree} (g : valid l v p) :
    Every (AtNode l v) p := by
  have node (q : PacketTree) (h : valid l v q) : AtNode l v q := by
    cases l
    · exact high_indices h
    · exact low_indices h
  induction p with
  | nil => exact node _ g
  | join a b ia ib => exact ⟨node _ g,ia g.1,ib g.2⟩
  | step a b ih => exact ⟨node _ g,ih g.1⟩

def Checks (l : Bool) (v : Weight) (p : PacketTree) :=
  let a : Test := fun x => decide (v x ∈ (reference v (samp l p)).live)
  Every (AtNode l v) p ∧ (l = true → LowFits p) ∧
    (marks a p).Nodup ∧ marks a p ⊆ ids (orig p) ∧
    (∀ x ∈ marks a p, v x ∈ (reference v (orig p)).live ↔ l = false) ∧
    ((if l then (ids (orig p)).length ≤ 2*popRequests p
      else 2*popRequests p ≤ (ids (orig p)).length) →
      (ids (orig p)).length + 48*(ids (samp l p)).length ≤
        48*((marks a p).length + 17*cost p))

theorem pass_checks (l : Bool) (s : Input) (nd : (ids (full s)).Nodup) (h : fits s) :
    Can injective (fun J => ∃ p, erase p = s ∧ ∀ v, J v → valid l v p ∧ Checks l v p)
      (28*(ids (full s)).length) := by
  apply (prepare_input l s injective).bind (m := 0)
  intro J sub q
  obtain ⟨p,rfl,g⟩ := q
  rw [erase_full] at nd
  have hp := (erase_fits p).mp h
  refine .leaf ⟨p,rfl,fun v hv => ⟨g v hv,every_index (g v hv),?_,
    check_marks (g v hv) hp nd (sub v hv)⟩⟩
  intro e
  subst l
  exact low_fits (g v hv) hp

end LinearMatroid.LaminarPackets
