import LinearMatroid.LocalOrder
import LinearMatroid.FractionalClaims

/-! Deletions used solely in the analysis of escaping win claims. -/
namespace LinearMatroid.ConeDeletion
open Classical LocalOrder ChainClaims
noncomputable section
variable {α β : Type}

/-- No more losers are promoted than old winners deleted. -/
theorem charge (M : Rank α) (A : Mask α) (xs : List α) :
    tally (fun x t => takeItem M A x t ∧ ¬ takeItem M allItems x t) xs ≤
    tally (fun x t => takeItem M allItems x t ∧ ¬ A x) xs := by
  have h :
      tally (fun x t => takeItem M A x t ∧ ¬ takeItem M allItems x t) xs +
        tally (takeItem M allItems) xs =
      tally (fun x t => takeItem M allItems x t ∧ ¬ A x) xs +
        tally (takeItem M A) xs := by
    induction xs with
    | nil => rfl
    | cons x t ih =>
      have imp := restrict_take (M := M) (t := t) (x := x)
        (show Sub A allItems from fun _ _ => trivial)
      have sub : takeItem M A x t → A x := fun p => p.1
      simp only [tally]
      grind
  rw [greedy_rank,greedy_rank] at h
  have le := total M (seen A xs) allItems xs
  rw [show pool (seen A xs) allItems xs = seen allItems xs by
    funext x; simp [pool,seen,allItems]; grind] at le
  omega

/-- A win claim is sound if x raises rank outside its forbidden set.
Deleting every cheaper forbidden element suffices. -/
theorem promote (M : Rank α) (A F : Mask α) (x : α) (t : List α)
    (live : A x) (cut : ∀ y ∈ t, F y → ¬A y)
    (win : M.r (fun y => ¬F y) < M.r (add x (fun y => ¬F y))) :
    takeItem M A x t := by
  exact ⟨live, Rank.smaller (fun y m h => cut y m.1 h m.2) win⟩

/-- If no list of k cheap keys hits every claim, repeatedly avoiding
the keys for forbidden and previously used blocks gives disjoint trials. -/
theorem pack (rows : List α) (blocks : α → List β) (d k : Nat)
    (short : ∀ r ∈ rows, (blocks r).length ≤ d)
    (escape : ∀ used : List β, used.length ≤ k →
      ∃ r ∈ rows, ∀ b ∈ blocks r, b ∉ used)
    (n : Nat) (avoid : List β) (budget : avoid.length + n*d ≤ k) :
    ∃ l : List α, l.length = n ∧ l ⊆ rows ∧
      (∀ r ∈ l, ∀ b ∈ blocks r, b ∉ avoid) ∧
      l.Pairwise (fun r s => ∀ b ∈ blocks r, b ∉ blocks s) := by
  induction n generalizing avoid with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨r,m,h⟩ := escape avoid (by omega)
    have len := short r m
    rw [Nat.succ_mul] at budget
    obtain ⟨l,e,s,u,p⟩ := ih (blocks r ++ avoid) (by rw [List.length_append]; omega)
    refine ⟨r::l,by simp [e],List.cons_subset.mpr ⟨m,s⟩,?_,List.pairwise_cons.mpr ⟨?_,p⟩⟩
    · intro v a
      rcases List.mem_cons.mp a with rfl|a
      · exact h
      exact fun b mb ma => u v a b mb (List.mem_append_right _ ma)
    · intro v a b mb ma
      exact u v a b ma (List.mem_append_left _ mb)

/-- Double counting the promotion events on a finite space of marks.
The upper bound permits a separate cost for every original winner. -/
theorem budget (marks : List α) (bad winners : List β)
    (up gone : β → α → Prop) (s : Nat) (cost : β → Nat)
    (lo : ∀ x ∈ bad, s ≤ count marks (up x))
    (hi : ∀ x ∈ winners, count marks (gone x) ≤ cost x)
    (pay : ∀ a ∈ marks, count bad (fun x => up x a) ≤ count winners (fun x => gone x a)) :
    bad.length * s ≤ (winners.map cost).sum := by
  have lower : bad.length * s ≤ (bad.map fun x => count marks (up x)).sum := by
    clear pay
    induction bad with
    | nil => simp
    | cons x xs ih =>
      have h := lo x (.head _)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have t := ih (fun y m => lo y (.tail _ m))
      omega
  have mono (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
      (l.map f).sum ≤ (l.map g).sum := by
    induction l with
    | nil => simp
    | cons x t ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (h x (.head _)) (ih (fun y m => h y (.tail _ m)))
  rw [FractionalClaims.transpose bad marks up] at lower
  have le := Nat.le_trans lower (mono marks _ _ pay)
  rw [← FractionalClaims.transpose winners marks gone] at le
  exact Nat.le_trans le (by
    clear pay lower le
    induction winners with
    | nil => simp
    | cons x t ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (hi x (.head _)) (ih (fun y m => hi y (.tail _ m))))

end
end LinearMatroid.ConeDeletion
