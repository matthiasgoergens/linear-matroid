import LinearMatroid.GapMerge
import LinearMatroid.SoftOrder

/-! Learning cross-group improvements and extending a tight local prefix. -/
namespace LinearMatroid.RivalDrain
open Classical LocalOrder LayoutSlack Offline SoftOrder
noncomputable section
variable {α : Type}

/-- In any induced graph choose the first remaining outsider z.
Either its neighbours or those of one earlier row fit in the cut cover.
Vertices outside the induced graph have already had their edges removed. -/
theorem peel (edge : α → α → Prop) (block : α → Nat) (z : α) (C : List α)
    (forward : ∀ b x, edge b x → block b < block x)
    (first : ∀ b x, edge b x → block z ≤ block x)
    (cover : ∀ b x, edge b x → block b < block z → block z ≤ block x →
      b ∈ C ∨ x ∈ C) :
    (∀ b, edge b z → b ∈ C) ∨
      ∃ b, edge b z ∧ ∀ x, edge b x → x ∈ C := by
  by_cases h : ∀ b, edge b z → b ∈ C
  · exact .inl h
  right
  obtain ⟨b,e,hb⟩ : ∃ b, edge b z ∧ b ∉ C := by grind
  exact ⟨b,e,fun x f => (cover b x f (forward b z e) (first b x f)).resolve_left hb⟩

theorem halve (m survivors edges k : Nat)
    (sparse : edges ≤ k*m) (heavy : (4*k+1)*survivors ≤ 2*edges) :
    2*survivors ≤ m := by
  apply Classical.byContradiction
  intro h
  have := Nat.mul_le_mul_left (2*k) (show m ≤ 2*survivors by omega)
  rw [Nat.add_mul,Nat.one_mul] at heavy
  rw [Nat.mul_assoc 4] at heavy
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_left_comm k 2] at this
  omega

/-- Every flattened prefix of length j already contains the first j-e
hard extractions, even when the cut goes through a report. -/
theorem covered {xs : IDs} {rs : List IDs} {w : Weight} {e : Nat}
    (d : Drain xs rs w e) :
    ∃ zs : IDs, zs.Perm xs ∧ zs.Pairwise (fun x y => w x ≤ w y) ∧
      ∀ j ≤ xs.length, zs.take (j-e) ⊆ rs.flatten.take j := by
  obtain ⟨zs,p,s,h⟩ := d.hard
  refine ⟨zs,p,s,?_⟩
  intro j hj
  by_cases a : e ≤ j
  · have b := d.prefix (j-e) (by omega)
    rw [Nat.sub_add_cancel a] at b
    exact List.Subset.trans (h _ (by omega)) b
  simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge a)]

theorem extend (M : Rank α) (xs : List α) (A T E : Mask α) (extras : List α) :
    deficit M xs A (pool T allItems extras) E ≤ deficit M xs A T E + extras.length := by
  have bound : M.r (pool T allItems extras) ≤ M.r T + extras.length := by
    rw [← total]
    have h (ys : List α) : tally (pick M T allItems) ys ≤ ys.length := by
      induction ys with
      | nil => exact Nat.le_refl _
      | cons x ys ih => simp only [tally,List.length_cons]; split <;> omega
    exact Nat.add_le_add_left (h _) _
  have mono : inside M xs A T E ≤ inside M xs A (pool T allItems extras) E := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      have imp : T x → pool T allItems extras x := Or.inl
      simp only [inside,tally] at *
      split <;> split <;> grind
  unfold deficit
  omega

theorem depth (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    {A T D E : Mask α} (at' : Sub A T) (td : Sub T D) (de : Sub D E)
    (extras : List α) (k e : Nat)
    (left : deficit M xs (fun _ => False) A E ≤ k)
    (right : deficit M xs (fun _ => False) D E ≤ k)
    (tight : deficit M xs A T D = 0) (small : extras.length ≤ e) :
    deficit M xs (fun _ => False) (pool T allItems extras) E ≤ 2*k+e := by
  have h := GapMerge.triangle M xs full at' td de
  dsimp only at h
  have := extend M xs (fun _ => False) T E extras
  omega

end
end LinearMatroid.RivalDrain
