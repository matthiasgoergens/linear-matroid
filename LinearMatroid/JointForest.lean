import LinearMatroid.PacketGreedy
import LinearMatroid.ContactForest
import LinearMatroid.ScanTotals

namespace LinearMatroid.JointForest
open PacketGreedy
variable {α : Type}

/-- Intersect away each excluded element, then take a union over
the retained ones. -/
theorem tight (s : Slack α) (xs : List α) (full : ∀ i, i ∈ xs)
    (empty : s.val (fun _ => False) = 0) (top : s.val (fun _ => True) = 0)
    (P : Mask α) :
    s.val P = 0 ↔ ∀ i j, P i → needs s i j → P j := by
  classical
  constructor
  · exact fun h i _ pi n => n P h pi
  intro closedP
  have isolateIn (i : α) (pi : P i) :
      ∃ a, s.val a = 0 ∧ a i ∧ Sub a P := by
    obtain ⟨a,ha,ai,rest⟩ := isolate s i (xs.filter fun j => decide (¬ P j)) top
      (fun j hj _ n => by
        have := List.mem_filter.mp hj
        exact (of_decide_eq_true this.2) (closedP i j pi n))
    refine ⟨a,ha,ai,fun j aj => ?_⟩
    exact Classical.byContradiction fun h => h ((rest j (by simp [full j,h]) aj).symm ▸ pi)
  have build (ys : List α) :
      ∃ a, s.val a = 0 ∧ Sub a P ∧ ∀ i ∈ ys, P i → a i := by
    induction ys with
    | nil => exact ⟨_,empty,fun _ h => False.elim h,by simp⟩
    | cons i ys ih =>
      obtain ⟨a,ha,sub,cov⟩ := ih
      by_cases pi : P i
      · obtain ⟨b,hb,bi,sb⟩ := isolateIn i pi
        refine ⟨_,(closed s a b ha hb).2,fun x h => Or.elim h (sub x) (sb x),?_⟩
        intro x hx px
        rcases List.mem_cons.mp hx with rfl|h
        · exact Or.inr bi
        · exact Or.inl (cov x h px)
      · refine ⟨_,ha,sub,?_⟩
        intro x hx px
        rcases List.mem_cons.mp hx with rfl|h
        · contradiction
        · exact cov x h px
  obtain ⟨a,ha,sub,cov⟩ := build xs
  have eq : a = P := funext fun i => propext ⟨sub i, cov i (full i)⟩
  rwa [← eq]

theorem additive (s : Slack α) (P : Mask α) (hp : s.val P = 0)
    (hc : s.val (fun i => ¬ P i) = 0) (X : Mask α) :
    s.val X = s.val (fun i => X i ∧ P i) + s.val (fun i => X i ∧ ¬ P i) := by
  have left := s.sub X P
  have right := s.sub (fun i => X i ∨ P i) (fun i => ¬ P i)
  have both := s.sub (fun i => X i ∧ P i) (fun i => X i ∧ ¬ P i)
  have e : (fun i => (X i ∨ P i) ∧ ¬ P i) = (fun i => X i ∧ ¬ P i) := by
    funext i; apply propext; grind
  have u : (fun i => X i ∧ P i ∨ X i ∧ ¬ P i) = X := by
    funext i; apply propext; grind
  rw [e] at right
  rw [u] at both
  omega

/-- A vertex can be a head and a tail. Move negative counts
to the opposite side. -/
theorem decode (p : α → Int) (tie : List (α × α) → Nat)
    (feasible : List (α × α) → Prop) (a b : List (α × α))
    (hb : feasible b)
    (chosen : ∀ c, feasible c → ContactForest.weight p c = ContactForest.weight p a →
      c ≠ a → tie a < tie c)
    (first : tie b ≤ tie a)
    (balance : (b.map Prod.snd ++ a.map Prod.fst).Perm
      (a.map Prod.snd ++ b.map Prod.fst)) : b = a := by
  have permSum {x y : List Int} (h : x.Perm y) : x.sum = y.sum := by
    induction h with
    | nil => rfl
    | cons | swap | trans => (try simp only [List.sum_cons] at *) <;> omega
  have eq := permSum (balance.map p)
  simp only [List.map_append, List.sum_append] at eq
  have h : ContactForest.weight p b = ContactForest.weight p a := by
    rw [ContactForest.signed,ContactForest.signed]
    omega
  exact Classical.byContradiction fun ne => (Nat.not_lt.mpr first) (chosen b hb h ne)

end LinearMatroid.JointForest
