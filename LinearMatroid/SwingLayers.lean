import LinearMatroid.SwingDefect
import LinearMatroid.IdealGap
import LinearMatroid.RankColours

/-! The prefix deficit of a basis tight on a chain of ideals
is bounded by one switch per antichain layer. -/
namespace LinearMatroid.Swing
open Classical SwapComponents IdealGap
variable {α : Type} (M : Rank α) (p : α → α → Prop)
  (xs : List α) (B S : Mask α)

def joinMask (I J : Mask α) : Mask α := fun x => I x ∨ J x

def LayerBudget (D : Mask α) (c : Nat) :=
  ∀ w : List α, w.Nodup → (∀ x ∈ w, D x) →
    (∀ x y, x ∈ w → y ∈ w → ¬ p x y) →
    (let T := fun x => x ∈ w
     M.r (attach (before p T) w) = M.r (before p T) + w.length ∧
     M.r (attach (late p T) w) = M.r (late p T)) → w.length ≤ c

private theorem counts {I J : Mask α} (ij : Sub I J) :
    hits xs B (fun x => I x ∨ (J x ∧ B x ∧ ¬ S x)) + hits xs B (fun x => J x ∧ S x) =
    hits xs B J + hits xs B (fun x => I x ∧ S x) := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    have := ij x
    simp only [hits,sizeOfMask,tally] at *
    grind

theorem layerStep (nd : xs.Nodup) (full : ∀ x, x ∈ xs) (s : ideal p S)
    (ind : ∀ K, hits xs B K ≤ M.r K)
    {I J : Mask α} (i : ideal p I) (j : ideal p J) (ij : Sub I J)
    (tight : hits xs B J = M.r J)
    (anti : ∀ x y, J x → ¬ I x → J y → ¬ I y → ¬ p x y)
    {c d : Nat} (cap : LayerBudget M p (fun x => J x ∧ ¬ I x ∧ B x ∧ ¬ S x) c)
    (prev : M.r I + M.r S ≤ M.r (joinMask S I) + hits xs B (fun x => I x ∧ S x) + d) :
    M.r J + M.r S ≤ M.r (joinMask S J) + hits xs B (fun x => J x ∧ S x) + (d+c) := by
  have si : ideal p (joinMask S I) := fun a b ab => Or.imp (s a b ab) (i a b ab)
  let K : Mask α := fun x => I x ∨ (J x ∧ B x ∧ ¬ S x)
  have ki : ideal p K := by
    rintro x y xy (iy|⟨jy,_,_⟩)
    · exact Or.inl (i x y xy iy)
    by_cases iy : I y
    · exact Or.inl (i x y xy iy)
    exact Or.inl (Classical.byContradiction fun ix => anti x y (j x y xy jy) ix jy iy xy)
  let t := xs.filter fun x => decide (K x ∧ ¬ joinMask S I x)
  have diff : ∀ x, x ∈ t ↔ K x ∧ ¬ joinMask S I x := by
    intro x; simp [t,full x]
  have mem (x) (h : x ∈ t) : J x ∧ ¬ I x ∧ B x ∧ ¬ S x := by
    have a := (diff x).mp h
    simp only [K,joinMask] at a
    grind
  have a : ∀ x y, x ∈ t → y ∈ t → ¬ p x y := fun x y u v =>
    anti x y (mem x u).1 (mem x u).2.1 (mem y v).1 (mem y v).2.1
  have nt : t.Nodup := nd.filter _
  obtain ⟨w,sub,eq,sw⟩ := defectWitness M ki si t nt diff a
  have bound := cap w (nt.sublist sub) (fun x h => mem x (sub.subset h))
    (fun x y u v => a x y (sub.subset u) (sub.subset v)) sw
  have inter : (fun x => K x ∧ joinMask S I x) = I := by
    funext x; simp only [K,joinMask]; grind
  rw [inter] at eq
  have subu : Sub (fun x => K x ∨ joinMask S I x) (joinMask S J) := by
    intro x
    have := ij x
    simp only [K,joinMask]
    grind
  have := counts xs B S ij
  have lo := ind K
  unfold K at lo
  unfold K at eq
  have mon := RankColours.monotone M xs full subu
  unfold K at mon
  omega

theorem layered (nd : xs.Nodup) (full : ∀ x, x ∈ xs) (s : ideal p S)
    (ind : ∀ K, hits xs B K ≤ M.r K)
    (L : Nat → Mask α) (b : Nat → Nat) (h : Nat)
    (start : L 0 = fun _ => False) (finish : L h = fun _ => True)
    (ideals : ∀ i, i ≤ h → ideal p (L i))
    (tight : ∀ i, i < h → hits xs B (L (i+1)) = M.r (L (i+1)))
    (inc : ∀ i, i < h → Sub (L i) (L (i+1)))
    (anti : ∀ i, i < h → ∀ x y, L (i+1) x → ¬ L i x → L (i+1) y → ¬ L i y → ¬ p x y)
    (cap : ∀ i, i < h → LayerBudget M p (fun x => L (i+1) x ∧ ¬ L i x ∧ B x ∧ ¬ S x) (b i)) :
    M.r S ≤ hits xs B S + ((List.range h).map b).sum := by
  have inv (i : Nat) (le : i ≤ h) : M.r (L i) + M.r S ≤
      M.r (joinMask S (L i)) + hits xs B (fun x => L i x ∧ S x) + ((List.range i).map b).sum := by
    induction i with
    | zero =>
      have eq : joinMask S (fun _ => False) = S := by funext x; simp [joinMask]
      rw [start,eq,M.zero]
      omega
    | succ i ih =>
      rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
      exact layerStep M p xs B S nd full s ind (ideals i (by omega)) (ideals _ le)
        (inc _ le) (tight _ le) (anti _ le) (cap _ le) (ih (by omega))
  have last := inv h (by omega)
  rw [finish] at last
  have u : joinMask S (fun _ => True) = fun _ => True := by funext x; simp [joinMask]
  have a : (fun x => True ∧ S x) = S := by funext x; simp
  rw [u,a] at last
  omega
end LinearMatroid.Swing
