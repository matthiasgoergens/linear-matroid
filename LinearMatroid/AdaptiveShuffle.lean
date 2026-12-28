import LinearMatroid.PacketGreedy

/-! A fixed address tree can be used across adaptive requests.
An active label must have an incident dependency within the current
cell. Even a terminal insertion pays only for its depth. -/
namespace LinearMatroid.AdaptiveShuffle
open PacketGreedy
variable {α : Type}

/-- Active in a tight interval implies a dependency from the original
request. The local relation may have had isolated labels removed. -/
theorem incident (s t : Slack α) (i : α) (xs : List α)
    (bot : t.val (fun _ => False) = 0)
    (top : t.val (fun _ => True) = 0)
    (active : t.val (fun x => x = i) ≠ 0 ∨ t.val (fun x => x ≠ i) ≠ 0)
    (lift : ∀ a b, a ≠ b → needs t a b → needs s a b)
    (full : ∀ a, a ∈ xs) :
    ∃ j ∈ xs, j ≠ i ∧ (needs s i j ∨ needs s j i) := by
  classical
  apply Classical.byContradiction
  intro h
  have out : ∀ j ∈ xs, j ≠ i → ¬ needs t i j := fun j hj ne dep =>
    h ⟨j,hj,ne,Or.inl (lift i j (Ne.symm ne) dep)⟩
  obtain ⟨u,hu,ui,only⟩ := isolate t i xs top out
  have single : u = fun x => x = i := by
    funext x
    exact propext ⟨only x (full x),fun e => e.symm ▸ ui⟩
  have build (l : List α) : ∃ a, t.val a = 0 ∧ ¬ a i ∧ ∀ j ∈ l, j ≠ i → a j := by
    induction l with
    | nil => exact ⟨_,bot,fun x => x,by simp⟩
    | cons j l ih =>
      obtain ⟨a,ha,na,prev⟩ := ih
      by_cases eq : j = i
      · exact ⟨a,ha,na,by grind⟩
      have no : ¬ needs t j i := fun dep => h ⟨j,full j,eq,Or.inr (lift j i eq dep)⟩
      have ex : ∃ b, t.val b = 0 ∧ b j ∧ ¬ b i := by
        apply Classical.byContradiction
        exact fun hn => no (fun b hb bj => Classical.byContradiction
          (fun bi => hn ⟨b,hb,bj,bi⟩))
      obtain ⟨b,hb,bj,bi⟩ := ex
      exact ⟨_,(closed t a b ha hb).2,by simp [na,bi],by grind⟩
  obtain ⟨a,ha,na,all⟩ := build xs
  have rest : a = fun x => x ≠ i := by
    funext x
    exact propext ⟨fun hx e => na (e ▸ hx),all x (full x)⟩
  rw [single] at hu
  rw [rest] at ha
  exact active.elim (fun e => e hu) (fun e => e ha)

/-- At the deepest visited depth j a witness at distance at least d
lies in the same cell. The extra terminal binary insertion occurs
only at the depth cap h. -/
theorem depthBill (k d j h q extra : Nat)
    (scale : k < 2^(q+1) * d) (width : 2^j * d ≤ 4*k)
    (last : extra = 0 ∨ (j = h ∧ extra ≤ 8*(h+1))) :
    j + 1 + extra ≤ 9*(q+3) := by
  have le : j ≤ q+2 := by
    apply Classical.byContradiction
    intro no
    have v := Nat.mul_le_mul_right d (Nat.pow_le_pow_right
      (by decide : 1 ≤ 2) (show q+1+2 ≤ j by omega))
    rw [Nat.pow_add _ (q+1) 2, Nat.mul_right_comm] at v
    omega
  omega

end LinearMatroid.AdaptiveShuffle
