import LinearMatroid.ProxyDistance
import LinearMatroid.SwapComponents

/-! Break a fictitious comparison promise into ordinary matroids and
discard the separators before making any comparisons. -/
namespace LinearMatroid.VirtualSplit
open InversionMatch OrderRepair SwapComponents Classical
noncomputable section
variable {α : Type}

/-- The witnesses only serve to prove existence of a compatible order. -/
theorem anchors (P : α → α → Prop) (p : Order α) (H : Mask α)
    (xs : List α) (full : ∀ x, x ∈ xs) : Nonempty (Anchors P p H) := by
  let good := fun x z => ¬H z ∧ (z = x ∨ P z x)
  have mx (x : α) (l : List α) : ∃ k : Nat,
      (∀ z ∈ l, good x z → p.pos z + 1 ≤ k) ∧
      (k = 0 ∨ ∃ z, good x z ∧ k = p.pos z + 1) := by
    induction l with
    | nil => exact ⟨0,by simp,.inl rfl⟩
    | cons y t ih =>
      obtain ⟨k,b,a⟩ := ih
      by_cases c : good x y ∧ k < p.pos y + 1
      · exact ⟨_,List.forall_mem_cons.mpr ⟨fun _ => Nat.le_refl _,fun z m e =>
          Nat.le_trans (b z m e) (Nat.le_of_lt c.2)⟩,.inr ⟨y,c.1,rfl⟩⟩
      exact ⟨k,List.forall_mem_cons.mpr ⟨fun h => Nat.le_of_not_gt (fun e => c ⟨h,e⟩),b⟩,a⟩
  refine ⟨⟨fun x => choose (mx x xs),fun x z h r =>
    (choose_spec (mx x xs)).1 z (full z) ⟨h,r⟩,?_⟩⟩
  intro x
  rcases (choose_spec (mx x xs)).2 with h|⟨z,⟨n,r⟩,e⟩
  · exact .inl h
  · exact .inr ⟨z,n,r,e⟩

/-- Predictions may include extra labels. One outside miss consumes
a distinct actual loser in the discarded set. -/
theorem miss (M : Rank α) (p q : Order α) (H W : Mask α)
    (same : ∀ x y, ¬H x → ¬H y → p.pos x < p.pos y → q.pos x < q.pos y)
    (keep : ∀ x, ¬H x → win M q x → W x)
    (xs : List α) (nd : xs.Nodup) (full : ∀ x, x ∈ xs) :
    (labels xs (fun x => win M p x ∧ ¬W x)).length ≤ (labels xs H).length := by
  let L := labels xs (fun x => win M p x ∧ ¬W x)
  have ok (x : α) (m : x ∈ L) : win M p x ∧ ¬W x :=
    by simpa [L,labels] using (List.mem_filter.mp m).2
  have ex (x : α) : ∃ y, x ∈ L → ¬H x → paired M p q x y := by
    by_cases d : x ∈ L ∧ ¬H x
    · obtain ⟨y,r,_⟩ := matching (ok x d.1).1 (fun h => (ok x d.1).2 (keep x d.2 h))
      exact ⟨y,fun _ _ => r⟩
    exact ⟨x,fun a b => (d ⟨a,b⟩).elim⟩
  let f := fun x => choose (ex x)
  have via (x : α) (m : x ∈ L) (n : ¬H x) : paired M p q x (f x) :=
    choose_spec (ex x) m n
  let g := fun x => if H x then x else f x
  have sub : L.map g ⊆ labels xs H := by
    intro y h
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
    apply List.mem_filter.mpr
    refine ⟨full _,decide_eq_true ?_⟩
    unfold g
    split
    · assumption
    rename_i n
    have r := inversion (via x m n)
    exact byContradiction fun a => Nat.lt_asymm (same _ _ n a r.1) r.2
  have nod : (L.map g).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ (show L.Nodup from List.Pairwise.filter _ nd)
    intro x y mx my ne eq
    unfold g at eq
    split at eq <;> split at eq
    · exact ne eq
    · exact (via y my ‹¬H y›).2.1.2 (eq ▸ (ok x mx).1)
    · exact (via x mx ‹¬H x›).2.1.2 (eq.symm ▸ (ok y my).1)
    · rename_i a b
      have r := via x mx a
      have s := via y my b
      rw [← eq] at s
      exact ne (endpoint (reversePair r).2.2 (reversePair s).2.2 r.1.2 s.1.2)
  simpa only [List.length_map] using nod.length_le_of_subset sub

/-- The local greedy bit on a piece after deletion. -/
def localWin (N : Rank α) (p : Order α) (B H : Mask α) (x : α) :=
  let A := fun y => B y ∧ ¬H y ∧ p.pos y < p.pos x
  B x ∧ ¬H x ∧ N.r A < N.r (add x A)

/-- Choose the local matroids before seeing any prices, even before
choosing the discard mask. Pieces can be unions of components. -/
theorem split (M : Rank α) (P : α → α → Prop)
    (tr : ∀ a b c, P a b → P b c → P a c) (t : Order α)
    (topo : ∀ x y, P x y → t.pos x < t.pos y)
    (xs : List α) (ord : order P xs) (nd : xs.Nodup) (full : ∀ x, x ∈ xs)
    (piece : α → Mask α) (own : ∀ x, piece x x)
    (cl : ∀ x, closed M P (piece x)) :
    ∃ N : Mask α → Rank α, ∀ (H : Mask α) (p : Order α),
      (∀ x y, P x y → ¬H x → ¬H y → p.pos x < p.pos y) →
      (labels xs (fun x => win M p x ∧ ¬localWin (N (piece x)) p (piece x) H x)).length ≤
      (labels xs H).length := by
  have irr : ∀ x, ¬P x x := fun x e => Nat.lt_irrefl _ (topo x x e)
  let N := fun B => if h : closed M P B then
    choose (decompose h irr xs ord nd full) else M
  refine ⟨N,fun H p safe => ?_⟩
  obtain ⟨A⟩ := anchors P p H xs full
  let q := virtual A t
  have legal := respects A t tr topo
  have same (x y : α) (hx : ¬H x) (hy : ¬H y) (lt : p.pos x < p.pos y) :
      q.pos x < q.pos y := by
    apply block
    rw [fixed A safe hx,fixed A safe hy]
    omega
  apply miss M p q H _ same _ xs nd full
  intro x hx w
  let I := fun y => q.pos y < q.pos x
  have i : ideal P I := fun a b e h => Nat.lt_trans (legal a b e) h
  have a : avail P I x := ⟨Nat.lt_irrefl _,fun y e => legal y x e⟩
  have j := (choose_spec (decompose (cl x) irr xs ord nd full)).2.1 I i x a (own x)
  refine ⟨own x,hx,?_⟩
  simp only [N,dite_eq_left (cl x)]
  exact Rank.smaller (fun y h => ⟨same y x h.2.1 hx h.2.2,h.1⟩) (j.mpr w)

/-- A proxy certified under an order promise incurs only one extra
miss per label discarded in hindsight from that promise. -/
theorem hidden (M N : Rank α) (P : α → α → Prop)
    (tr : ∀ a b c, P a b → P b c → P a c) (t : Order α)
    (topo : ∀ x y, P x y → t.pos x < t.pos y)
    (xs : List α) (nd : xs.Nodup) (full : ∀ x, x ∈ xs)
    (k : Nat) (cost : ∀ q : Order α, (∀ x y, P x y → q.pos x < q.pos y) →
      (labels xs (ProxyDistance.gap M N q)).length ≤ k)
    (D : Mask α) (p : Order α)
    (safe : ∀ x y, P x y → ¬D x → ¬D y → p.pos x < p.pos y) :
    (labels xs (ProxyDistance.gap M N p)).length ≤ (labels xs D).length + k := by
  obtain ⟨A⟩ := anchors P p D xs full
  have h := cost (virtual A t) (respects A t tr topo)
  apply Nat.le_trans _ (Nat.add_le_add_left h (labels xs D).length)
  apply ProxyDistance.stability M N p (virtual A t) D _ xs nd full
  intro x y hx hy lt
  apply block
  rw [fixed A safe hx,fixed A safe hy]
  omega

end
end LinearMatroid.VirtualSplit
