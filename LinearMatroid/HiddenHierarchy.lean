import LinearMatroid.Freeze

/-! Rank identities for interleaving hidden and actual interval
cuts with arbitrary direct summand projections. -/
namespace LinearMatroid.HiddenHierarchy
open Freeze LocalOrder
variable {α : Type} (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
include xs full

theorem mono {A B : Mask α} (h : Sub A B) : M.r A ≤ M.r B := by
  have t := total M A B xs
  rw [show pool A B xs = B by
    funext x
    simp only [pool,seen,full,true_and]
    exact propext ⟨fun e => e.elim (h x) id,Or.inr⟩] at t
  omega

/-- P is the earlier prefix, U its greedy basis, I the current
interval and L the later greedy winners. Their marginal rank is
unchanged even over P ∪ I. The two contractions agree inside I. -/
theorem interval (U P I L X : Mask α) (up : Sub U P) (xi : Sub X I)
    (span : M.r U = M.r P)
    (late : M.r (join (join P I) L) + M.r U =
      M.r (join U L) + M.r (join P I)) :
    M.r (join (join U L) X) + M.r P = M.r (join P X) + M.r (join U L) := by
  have h := dr M xs full up X
  have f := mono M xs full (show Sub (join U X) (join P X) from
    fun y hy => Or.imp (up y) id hy)
  have a := dr M xs full (show Sub U (join U X) from fun _ => Or.inl) L
  have b := dr M xs full (show Sub (join U X) (join P I) from
    fun y hy => Or.imp (up y) (xi y) hy) L
  rw [show join (join U L) X = join (join U X) L by
    funext x; simp [join,or_right_comm]]
  omega

omit xs full in
/-- A local fundamental swap lifts by adjoining exactly the winners
outside the current node. -/
theorem swap (G S : Mask α) (b x : α) (inside : S b) :
    join (fun y => G y ∧ ¬S y)
      (add x (fun y => G y ∧ S y ∧ y ≠ b)) =
      add x (fun y => G y ∧ y ≠ b) := by
  funext y
  simp only [join,add]
  grind

omit xs full in
/-- A connected induced graph inside a graph split must be monochrome. -/
theorem contained (S : Mask α) (edge : α → α → Prop) (colour : α → Nat)
    (sep : ∀ x y, S x → S y → edge x y → colour x = colour y)
    (conn : ∀ A : Mask α, (∃ x, S x ∧ A x) → (∃ y, S y ∧ ¬ A y) →
      ∃ x y, S x ∧ S y ∧ A x ∧ ¬ A y ∧ edge x y)
    (x y : α) (hx : S x) (hy : S y) : colour x = colour y := by
  by_cases e : colour x = colour y
  · exact e
  obtain ⟨u,v,hu,hv,eq,ne,uv⟩ := conn (fun z => colour x = colour z)
    ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  exact False.elim (ne (eq.trans (sep u v hu hv uv)))

omit xs full in
theorem visits (n v mixed descent volume terminal scores : Nat)
    (flow : v ≤ n + mixed + descent + terminal)
    (risk : 5*mixed ≤ v) (paid : descent ≤ volume)
    (gaps : terminal ≤ 4*n + 2*scores) :
    4*v ≤ 25*n + 5*volume + 10*scores := by omega

end LinearMatroid.HiddenHierarchy
