import LinearMatroid.CrossKernel
import LinearMatroid.CrossEigen
import LinearMatroid.SharedSample

/-! Prediction from one larger release, conditional on the union of
the two samples. Cheap predecessors are given by the tail in the
usual descending greedy list. -/
namespace LinearMatroid.CrossRelease
open Classical LocalOrder SharedSample
noncomputable section
variable {α : Type}

def wins (M : Rank α) (B : Mask α) (x : α) (tail : List α) (T : Mask α) :=
  pick M (frozen B T) (active B T) x tail

theorem mono (M : Rank α) (B : Mask α) (x : α) (tail : List α)
    {T U : Mask α} (sub : Sub T U) (h : wins M B x tail T) :
    wins M B x tail U := by
  have back : Sub (frozen B U) (frozen B T) := fun y a =>
    ⟨a.1, fun t => a.2 (sub y t)⟩
  refine ⟨fun a => h.1 (back x a), Rank.smaller ?_ h.2⟩
  intro y a
  by_cases c : frozen B T y
  · exact Or.inl c
  exact Or.inr ⟨(a.resolve_left (fun u => c (back y u))).1,c⟩

def part : List α → Word → Bool → Mask α
  | r::rs, b::bs, flag => fun x => (b = flag ∧ x = r) ∨ part rs bs flag x
  | _, _, _ => fun _ => False

def meet : List α → Word → Word → List α
  | r::rs, b::bs, c::cs =>
    if b && c then r :: meet rs bs cs else meet rs bs cs
  | _, _, _ => []

theorem shared (rows : List α) (u v : Word)
    (hu : u.length = rows.length) (hv : v.length = rows.length) :
    (meet rows u v).length = common u v ∧
    Sub (part rows u true) (fun x => part rows v false x ∨ x ∈ meet rows u v) := by
  induction rows generalizing u v with
  | nil =>
    simp at hu hv
    subst u v; simp [meet,common,part,Sub]
  | cons r rs ih =>
    cases u with
    | nil => simp at hu
    | cons b bs =>
      cases v with
      | nil => simp at hv
      | cons c cs =>
        simp at hu hv
        obtain ⟨e,h⟩ := ih bs cs hu hv
        unfold Sub at *
        cases b <;> cases c <;> simp [part,meet,common,e] <;> grind

def missed (M : Rank α) (B : Mask α) (x : α) (tail rows : List α) (u : Word) :=
  wins M B x tail (part rows u true) ∧
    ∀ J : List α, J.length ≤ 2 →
      ¬ wins M B x tail (fun y => part rows u false y ∨ y ∈ J)

theorem intersect (M : Rank α) (B : Mask α) (x : α) (tail rows : List α)
    (u v : Word) (hu : u.length = rows.length) (hv : v.length = rows.length)
    (a : missed M B x tail rows u) (b : missed M B x tail rows v) :
    3 ≤ common u v := by
  obtain ⟨e,h⟩ := shared rows u v hu hv
  apply Nat.le_of_not_gt
  intro bad
  exact b.2 (meet rows u v) (by omega) (mono M B x tail h a.1)

/-- The conditional miss probability is at most the cube of the test
bias w/(1+w), for w between zero and one third. No hypotheses on
representability, the input order or the choice of the row union. -/
theorem cube (M : Rank α) (B : Mask α) (x : α) (tail rows : List α)
    (w : Rat) (lo : 0 ≤ w) (hi : 3*w ≤ 1) :
    (1+w)^3 * mass w rows.length (fun u => if missed M B x tail rows u then 1 else 0)
      ≤ w^3 * (1+w)^rows.length := by
  obtain ⟨l,f,b,r⟩ := eigen w lo hi
  apply biased w _ l _ lo b f r
  · intro u _; split <;> simp
  intro u v hu hv a c
  have h (z : Word) (p : (if missed M B x tail rows z then (1 : Rat) else 0) ≠ 0) :
      missed M B x tail rows z := by split at p <;> simp_all
  exact intersect M B x tail rows u v hu hv (h u a) (h v c)

end
end LinearMatroid.CrossRelease
