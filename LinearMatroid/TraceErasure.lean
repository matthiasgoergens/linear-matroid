import LinearMatroid.CommonErasure
import LinearMatroid.CellGate

/-! Pay only for the earlier labels actually exposed on the executed visits. -/
namespace LinearMatroid.TraceErasure
open Classical LocalOrder
noncomputable section
variable {V I J : Type}

def shadow (prior : J → List V) (cut : J → Mask V) (failed : J → List I)
    (owns : J → I → Mask V) (i : I) : Mask V :=
  fun y => ∃ j, y ∈ prior j ∧ cut j y ∧ i ∈ failed j ∧ owns j i y

theorem promote (M : Rank V) (prior : J → List V) (cut : J → Mask V)
    (failed : J → List I) (owns : J → I → Mask V) (x : V) (j : J)
    (active Z : Mask V) (live : active x)
    (rank : M.r (fun y => ¬cut j y) < M.r (add x (fun y => ¬cut j y)))
    (cover : ∀ y ∈ prior j, cut j y → Z y ∨ ∃ i ∈ failed j, owns j i y)
    (erase : ∀ y, Z y → ¬active y)
    (hit : ∀ i ∈ failed j, ∀ y, shadow prior cut failed owns i y → ¬active y) :
    takeItem M active x (prior j) := by
  apply ConeDeletion.promote M _ _ _ _ live _ rank
  intro y p c
  obtain h|⟨i,f,a⟩ := cover y p c
  · exact erase y h
  · exact hit i f y ⟨j,p,c,f,a⟩

theorem activate (threshold certified missed : Nat) (safe : certified ≤ threshold)
    (passes : missed ≤ threshold) (lost : certified < missed) :
    ChainProbe.flip threshold certified missed ∧
    ∀ later, later ≤ certified → later ≤ threshold :=
  ⟨CellGate.shortfall passes (Nat.not_le_of_gt lost),fun _ h => Nat.le_trans h safe⟩

/-- Count both surviving and removed losers, even if a shadow contains
its own target. -/
theorem hitCost (M : Rank V) (A : Mask V) (xs : List V)
    (hit : V → List V → Prop)
    (wins : ∀ x t, hit x t → A x → takeItem M A x t) :
    tally (fun x t => hit x t ∧ ¬takeItem M allItems x t) xs ≤
      tally (fun x _ => ¬A x) xs := by
  have bound (l : List V) :
      tally (fun x t => hit x t ∧ ¬takeItem M allItems x t) l +
      tally (fun x t => takeItem M allItems x t ∧ ¬A x) l ≤
      tally (fun x _ => ¬A x) l +
      tally (fun x t => takeItem M A x t ∧ ¬takeItem M allItems x t) l := by
    induction l with
    | nil => simp [tally]
    | cons x t ih =>
      have := wins x t
      simp only [tally]
      grind
  have := ConeDeletion.charge M A xs
  specialize bound xs
  omega

theorem residual (z y x : Nat) (reach : z ≤ y) (prior : y ≤ x)
    (boundary : ¬ z < x) : z = y := by omega

end
end LinearMatroid.TraceErasure

namespace LinearMatroid.TraceErasure

/-- A maximal disjoint subfamily of failures supplies a transversal.
The selected visits can be unrelated for different earlier labels. -/
theorem transversal {J I : Type} (fails : J → List I) (needed : J → Prop)
    (selected : List J) (d k : Nat)
    (short : ∀ j ∈ selected, (fails j).length ≤ d)
    (few : selected.length ≤ k)
    (maximal : ∀ j, needed j → ∃ i ∈ fails j, ∃ u ∈ selected, i ∈ fails u) :
    ∃ ids : List I, ids.length ≤ k*d ∧
      ∀ j, needed j → ∃ i ∈ fails j, i ∈ ids := by
  refine ⟨selected.flatMap fails,?_,?_⟩
  · apply Nat.le_trans _ (Nat.mul_le_mul_right d few)
    clear few maximal
    induction selected with
    | nil => simp
    | cons j l ih =>
      have := short j (.head _)
      specialize ih (fun u h => short u (.tail _ h))
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      omega
  · intro j h
    obtain ⟨i,a,u,b,c⟩ := maximal j h
    exact ⟨i,a,List.mem_flatMap.mpr ⟨u,b,c⟩⟩

end LinearMatroid.TraceErasure
