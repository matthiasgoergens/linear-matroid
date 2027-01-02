import LinearMatroid.HallPrereq

/-! Test public ideals that span the candidate labels. A maximal
set leaving x live gives an equivalent hyperplane test. -/
namespace LinearMatroid.HallInterior
open InversionMatch DirectExchange ExchangeCover SwapComponents HallReverse HallPrereq
variable {α : Type} {M : Rank α} {p q : Order α} {P A : α → α → Prop}
  {G W I L : Mask α} {x : α}

def interior (P : α → α → Prop) (L : Mask α) : Mask α :=
  fun z => L z ∧ ∀ i, P i z → L i

def spans (M : Rank α) (I W : Mask α) :=
  ∀ t, W t → ¬raises M t I

def unavoidable (M : Rank α) (P : α → α → Prop) (p : Order α) (W : Mask α) (x : α) :=
  ∀ I, ideal P I → spans M I W → ¬raises M x (ctx p I x)

def maximalLive (M : Rank α) (x : α) (L : Mask α) :=
  raises M x L ∧ ∀ U, Sub L U → raises M x U → Sub U L

theorem inner (tp : ∀ i j k, P i j → P j k → P i k) :
    ideal P (interior P L) :=
  fun i j a h => ⟨h.2 _ a,fun z b => h.2 _ (tp z i j b a)⟩

theorem avoid (hp : respects P p) (hq : respects A q)
    (tr : ∀ i j k, A i j → A j k → A i k)
    (sub : ∀ i j, P i j → A i j)
    (fixed : ∀ r, respects A r → ∀ i, win M r i ↔ G i)
    (w : win M p x) (ik : ideal P I) (live : raises M x (ctx p I x)) :
    ∃ t, guardAt M p P A G x t ∧ raises M t I := by
  obtain ⟨t,v⟩ := choose q hq tr fixed w live
  refine ⟨t,⟨v.newWin,?_⟩,Rank.smaller (fun _ h => Or.inl h) v.gain⟩
  by_cases e : t = x
  · exact Or.inl e
  exact Or.inr ⟨w,v.exchange P hp (fun _ r i j a => r _ _ (sub i j a)) ik e,
    v.forward e⟩

theorem forced (hp : respects P p) (hq : respects A q)
    (tr : ∀ i j k, A i j → A j k → A i k)
    (sub : ∀ i j, P i j → A i j)
    (fixed : ∀ r, respects A r → ∀ i, win M r i ↔ G i)
    (w : win M p x) (cover : Sub (guardAt M p P A G x) W) :
    unavoidable M P p W x := by
  intro J ij sp live
  obtain ⟨t,d,l⟩ := avoid hp hq tr sub fixed w ij live
  exact sp t (cover t d) l

/-- Greedily extend in the bounded position order. -/
theorem extendLive (p : Order α) (h : raises M x I) :
    ∃ L, Sub I L ∧ maximalLive M x L := by
  suffices ∀ n : Nat, ∃ L, Sub I L ∧ raises M x L ∧
      ∀ U, Sub L U → raises M x U → ∀ z, p.pos z < n → U z → L z by
    obtain ⟨L,a,b,c⟩ := this p.size
    exact ⟨L,a,b,fun U s w z => c U s w z (p.bound z)⟩
  intro n
  induction n with
  | zero => exact ⟨I,fun _ a => a,h,fun _ _ _ _ l => False.elim (Nat.not_lt_zero _ l)⟩
  | succ n ih =>
    obtain ⟨L,a,b,c⟩ := ih
    by_cases e : ∃ z, p.pos z = n ∧ raises M x (add z L)
    · obtain ⟨z,f,w⟩ := e
      refine ⟨add z L,fun i u => Or.inr (a i u),w,?_⟩
      intro U s v i l u
      by_cases g : p.pos i = n
      · exact Or.inl (p.inj (g.trans f.symm))
      exact Or.inr (c U (fun j k => s j (Or.inr k)) v i (by omega) u)
    · refine ⟨L,a,b,?_⟩
      intro U s v i l u
      by_cases g : p.pos i = n
      · exact False.elim (e ⟨i,g,Rank.smaller (fun j a =>
          a.elim (fun eq => eq.symm ▸ u) (s j)) v⟩)
      exact c U s v i (by omega) u

theorem criterion (tp : ∀ i j k, P i j → P j k → P i k) :
    unavoidable M P p W x ↔
    ∀ L, maximalLive M x L → (∀ i, p.pos i < p.pos x → L i) →
      ¬ spans M (interior P L) W := by
  constructor
  · intro u L m f s
    apply u _ (inner tp) s
    exact Rank.smaller (fun i h => h.elim And.left (f i)) m.1
  · intro h J ij a v
    obtain ⟨L,s,m⟩ := extendLive p v
    apply h L m (fun i l => s i (Or.inr l))
    intro t w g
    apply a t w
    exact Rank.smaller (fun j b => ⟨s j (Or.inl b),fun k e =>
      s k (Or.inl (ij k j e b))⟩) g

/-- An obstruction must cross the hyperplane along a public edge
leading to a real candidate, with strict timing on both sides. -/
theorem crossing (hp : respects P p) (hq : respects A q)
    (tr : ∀ i j k, A i j → A j k → A i k)
    (tp : ∀ i j k, P i j → P j k → P i k)
    (sub : ∀ i j, P i j → A i j)
    (fixed : ∀ r, respects A r → ∀ i, win M r i ↔ G i)
    (w : win M p x) (inside : Sub (guardAt M p P A G x) L)
    (pre : ∀ i, p.pos i < p.pos x → L i) (live : raises M x L) :
    ∃ t z, G t ∧ HallPair.hit M P A p t x ∧ raises M t (interior P L) ∧
      P z t ∧ ¬ L z ∧ p.pos x < p.pos z ∧ p.pos z < p.pos t := by
  have l : raises M x (ctx p (interior P L) x) :=
    Rank.smaller (fun i h => h.elim And.left (pre i)) live
  obtain ⟨t,d,a⟩ := avoid hp hq tr sub fixed w (inner tp) l
  have tl := inside t d
  have eq (i : α) (J : Mask α) (m : J i) : add i J = J := by
    funext j; unfold add; grind
  have ne : t ≠ x := by
    intro g
    subst t
    unfold raises at live
    rw [eq _ _ tl] at live
    omega
  have ht := d.2.resolve_left ne
  have zed : ∃ z, P z t ∧ ¬ L z := by
    apply Classical.byContradiction
    intro n
    have m : interior P L t := ⟨tl,fun z e => Classical.byContradiction
      (fun b => n ⟨z,e,b⟩)⟩
    unfold raises at a
    rw [eq _ _ m] at a
    omega
  obtain ⟨z,b,n⟩ := zed
  refine ⟨t,z,d.1,ht,a,b,n,?_,hp z t b⟩
  have e : z ≠ x := fun g => Nat.lt_asymm (hq z t (sub z t b))
    (g.symm ▸ hq t x ht.2.2.1)
  have u : p.pos z ≠ p.pos x := fun g => e (p.inj g)
  have v := mt (pre z) n
  omega

end LinearMatroid.HallInterior
