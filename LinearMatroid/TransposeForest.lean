import LinearMatroid.LocalTransfer

/-! Rank identities for transposing support incidence without a representation.
Each list is processed from the right (cheapest first). -/
namespace LinearMatroid.TransposeForest
open LocalOrder Freeze HiddenFrame
variable {α : Type}

def context (S : Mask α) (l : List α) : Mask α := fun i => S i ∨ i ∈ l

/-- Given the complementary rows, omit all columns that miss the test
set. Their dependencies may themselves be omitted. -/
theorem localRank (M : Rank α) (S V : Mask α) (l : List α)
    (hits : ∀ x, V x → x ∈ l)
    (step : ∀ t x a, l = a ++ x::t → ¬ V x → Sp M (context S t) x) :
    M.r (context S l) = M.r (join S V) := by
  have aux (t : List α) (tail : ∃ a, l = a ++ t) :
      M.r (context (join S V) t) = M.r (join S V) := by
    induction t with
    | nil => simp [show ∀ U : Mask α, context U [] = U by intro U; funext i; simp [context]]
    | cons x t ih =>
      obtain ⟨a,ha⟩ := tail
      have s : Sp M (context (join S V) t) x := by
        by_cases h : V x
        · unfold Sp
          rw [show add x (context (join S V) t) = context (join S V) t by
            funext i; unfold add context join; grind]
          exact Nat.le_refl _
        · exact up (step t x a ha h) (by unfold context join Sub; grind)
      rw [show context (join S V) (x::t) = add x (context (join S V) t) by
        funext i; simp only [context,add,List.mem_cons]; grind]
      have := M.step x (context (join S V) t)
      specialize ih ⟨a ++ [x], by simp [ha]⟩
      unfold Sp at s
      omega
  rw [← aux l ⟨[],rfl⟩, show context (join S V) l = context S l by
    funext i; unfold join context; grind]

/-- Disjoint tests: A and B each omit one block, C omits both.
Each column misses at least one block. The reverse bound is rank
submodularity when the two backgrounds cover a basis. -/
theorem separate (M : Rank α) (A B C : Mask α) (l : List α)
    (ca : Sub C A) (cb : Sub C B)
    (step : ∀ t x a, l = a ++ x::t →
      Sp M (context A t) x ∨ Sp M (context B t) x) :
    M.r (context A l) + M.r (context B l) + M.r C ≤
      M.r (context C l) + M.r A + M.r B := by
  induction l with
  | nil => simp [show ∀ U : Mask α, context U [] = U by intro U; funext i; simp [context]]; omega
  | cons x t ih =>
    specialize ih (fun u y a h => step u y (x::a) (by simp [h]))
    have ha := M.diminish x (context C t) (context A t)
      (fun _ h => h.imp_left (ca _))
    have hb := M.diminish x (context C t) (context B t)
      (fun _ h => h.imp_left (cb _))
    have eq (U : Mask α) : context U (x::t) = add x (context U t) := by
      funext i; simp only [context,add,List.mem_cons]; grind
    rw [eq,eq,eq]
    have h := step t x [] rfl
    unfold Sp at h
    omega

/-- A leaf column recovers its only omitted row even when some of
its certified predecessors were not incident to the leaf edge. -/
theorem leaf (M : Rank α) (P V : Mask α) (b x : α)
    (minimal : ¬ Sp M P x) (works : Sp M (add b P) x)
    (avail : Sub P V) (present : V x) : Sp M V b :=
  up (exch works minimal) (by unfold Sub add at *; grind)

end LinearMatroid.TransposeForest
