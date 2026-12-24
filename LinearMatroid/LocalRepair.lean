import LinearMatroid.Cover

/-! A local Borůvka step for any candidate basis. The neighbours of
x are the basis labels in its fundamental circuit. -/
namespace LinearMatroid.LocalRepair
open Classical
variable {α : Type}

/-- Cheaper labels lie in the hyperplane missing the cocircuit.
The chosen representative is outside that hyperplane. -/
theorem safe (M : Rank α) (H : Mask α) (x : α) (t : List α)
    (out : M.r H < M.r (add x H)) (cheap : ∀ y ∈ t, H y) :
    takeItem M allItems x t :=
  ⟨trivial, Rank.smaller (fun y h => cheap y h.1) out⟩

def bad (w : α → Nat) (edge : α → α → Prop) (b x : α) :=
  edge b x ∧ w x < w b

/-- Every common nominee is an outsider with two improving exchanges. -/
theorem collision (B : Mask α) (w : α → Nat) (edge : α → α → Prop)
    (f : α → α) (choice : ∀ b, B b → f b = b ∨ (¬ B (f b) ∧ bad w edge b (f b)))
    (b c : α) (hb : B b) (hc : B c) (ne : b ≠ c) (eq : f b = f c) :
    bad w edge b (f b) ∧ bad w edge c (f b) := by
  have a := choice b hb
  have d := choice c hc
  grind

theorem repair (B : Mask α) (w : α → Nat) (edge : α → α → Prop)
    (f : α → α) (choice : ∀ b, B b → f b = b ∨ (¬ B (f b) ∧ bad w edge b (f b)))
    (one : ∀ x b c, bad w edge b x → bad w edge c x → b = c)
    (bs : List α) (nd : bs.Nodup) (mem : ∀ b ∈ bs, B b) : (bs.map f).Nodup := by
  exact List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun {b c} hb hc ne eq => by
      have h := collision B w edge f choice b c (mem b hb) (mem c hc) ne eq
      exact ne (one _ _ _ h.1 h.2)) nd)

end LinearMatroid.LocalRepair
