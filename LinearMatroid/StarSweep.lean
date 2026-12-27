import LinearMatroid.TwoSuspects

namespace LinearMatroid.TwoSuspects
open Classical InversionMatch SwapComponents ExchangeCover ExchangeSaturation SelfWitness
noncomputable section
variable {α : Type} {M : Rank α} {p q : Order α} {P F : α → α → Prop}
  {C : α} {S : Mask α} {a : α → α}

def outsideRows (F : α → α → Prop) (q : Order α) (S : Mask α) (n : Nat) : Mask α :=
  fun v => ∀ x, S x → n ≤ q.pos x → out F x v

def stage (F : α → α → Prop) (q : Order α) (S : Mask α) (C : α) (n : Nat) : Mask α :=
  cup (cap (outsideRows F q S n) (cup (out F C) (pre q C)))
    (fun v => pre q C v ∧ q.pos v < n)

theorem beforeOut (h : Setup M p q P F) {x y : α} (e : F x y) : out F y x := by
  have := h.hp _ _ e
  exact ⟨fun w => by subst y; omega,fun w => Nat.lt_asymm this (h.hp _ _ w)⟩

/-- A further loss needs a fresh hit if the singleton rows have
no backwards F arcs to earlier singleton hits. -/
theorem starSweep (h : Setup M p q P F) (lc : Loss M p q C)
    (loss : ∀ x, S x → Loss M p q x)
    (one : ∀ x, S x → Solo M p q P F x (a x))
    (sep : ∀ x, S x → out F x C)
    (tri : ∀ x z, S x → S z → F x (a z) → q.pos x ≤ q.pos z) :
    ∃ y, hit M p q P F C y ∧ ∀ x, S x → y ≠ a x := by
  apply Classical.byContradiction
  intro fail
  have cover (y : α) (hy : hit M p q P F C y) : ∃ x, S x ∧ y = a x := by
    apply Classical.byContradiction
    intro bad
    exact fail ⟨y,hy,fun x sx eq => bad ⟨x,sx,eq⟩⟩
  have own (x : α) (sx : S x) : F x (a x) := by
    obtain ⟨y,d⟩ := existsMeet (loss x sx)
    obtain ⟨u,g,_⟩ := inside h h.hp (loss x sx) d
    rw [← one x sx u g]
    exact g.2.2.2
  have jk (n : Nat) : ideal F (outsideRows F q S n) :=
    fun i j e v x sx l => idealOut h x i j e (v x sx l)
  have jc (n : Nat) : outsideRows F q S n C := fun x sx _ => sep x sx
  have k := idealOut h C
  have live (n : Nat) (bound : n ≤ q.pos C) : raises M C (stage F q S C n) := by
    induction n with
    | zero =>
      apply Classical.byContradiction
      intro dead
      have sub : Sub (stage F q S C 0) (outsideRows F q S 0) :=
        fun _ e => e.elim And.left (fun w => False.elim (Nat.not_lt_zero _ w.2))
      have i : ideal P (stage F q S C 0) := by
        intro u v e w
        exact Or.inl ⟨jk 0 _ _ (h.sub _ _ e) (sub _ w),
          idealsCup (weaker h k) (pq h C) _ _ e
            (w.elim And.right (fun f => Or.inr f.1))⟩
      have v : avail P (stage F q S C 0) C :=
        ⟨fun e => e.elim (fun w => w.2.elim (fun u => u.1 rfl) (Nat.lt_irrefl _))
          (fun w => Nat.lt_irrefl _ w.1),fun x e =>
            Or.inl ⟨jk 0 _ _ (h.sub _ _ e) (jc 0),Or.inr (h.hq _ _ e)⟩⟩
      obtain ⟨r,hr,eq⟩ := prefixOrder h i v
      have h' : Setup M p r P F := { h with hq := hr }
      have l : Loss M p r C := ⟨lc.1,by change ¬ raises M C (pre r C); rwa [eq]⟩
      obtain ⟨y,d⟩ := existsMeet l
      obtain ⟨u,g,_⟩ := inside h' h.hp l d
      have w : stage F q S C 0 u := by rw [← eq]; exact g.2.2.1
      obtain ⟨x,sx,rfl⟩ := cover u ⟨g.1,g.2.1,
        w.elim (fun f => f.2.resolve_left (fun b => b.2 g.2.2.2)) (fun b => b.1),g.2.2.2⟩
      exact (sub _ w x sx (Nat.zero_le _)).2 (own x sx)
    | succ n ih =>
      apply Classical.byContradiction
      intro dead
      specialize ih (Nat.le_of_succ_le bound)
      let U := stage F q S C (n+1)
      let J := outsideRows F q S n
      let K := out F C
      let L := cup J K
      let T := fun v => ∀ x, S x → q.pos x = n → out F (a x) v
      have it : ideal F T := fun i j e v x sx l => idealOut h _ i j e (v x sx l)
      obtain ⟨b,hb,bt⟩ := front h.hp it
      obtain ⟨t,ht,tl⟩ := front hb (idealsCup (jk n) k)
      have i : ideal P U := idealsCup
        (idealsCap (weaker h (jk _)) (idealsCup (weaker h k) (pq h C)))
        (fun _ _ e w => ⟨pq h C _ _ e w.1,Nat.lt_trans (h.hq _ _ e) w.2⟩)
      have v : avail P U C :=
        ⟨fun e => e.elim (fun w => w.2.elim (fun u => u.1 rfl) (Nat.lt_irrefl _))
          (fun w => Nat.lt_irrefl _ w.1),fun x e =>
            Or.inl ⟨jk _ _ _ (h.sub _ _ e) (jc _),Or.inr (h.hq _ _ e)⟩⟩
      obtain ⟨r,hr,eq⟩ := prefixOrder h i v
      have l : Loss M t r C := ⟨(h.fixed t ht C).mpr lc.1,
        by change ¬ raises M C (pre r C); rwa [eq]⟩
      obtain ⟨y,d⟩ := existsMeet l
      obtain ⟨_,no,g,_,rev⟩ := legal (fun i j e => ht i j (h.sub _ _ e)) hr l d
      have ny : ¬ win M p y := fun w => no ((h.fixed t ht y).mpr w)
      have uy : U y := by rw [← eq]; exact rev
      have first : L y := by
        apply Classical.byContradiction
        intro late
        have cy : F C y := by
          apply Classical.byContradiction
          intro f
          exact late (Or.inr ⟨fun u => ny (u.symm ▸ lc.1),f⟩)
        have cheap : pre q C y := uy.elim (fun w => w.2.resolve_left (fun z => z.2 cy)) And.left
        obtain ⟨z,sz,rfl⟩ := cover y ⟨ny,g,cheap,cy⟩
        have ge : n ≤ q.pos z := by
          apply Classical.byContradiction
          intro bad
          exact late (Or.inl fun x sx hx =>
            ⟨fun w => ny (w.symm ▸ (loss x sx).1),fun f => by have := tri x z sx sz f; omega⟩)
        have dot := (flip d).2.2
        rcases Nat.eq_or_lt_of_le ge with same|after
        · have delay (u : α) (ou : out F (a z) u) : t.pos u < t.pos (a z) := by
            by_cases lu : L u
            · exact (tl _ _).mpr (Or.inl ⟨lu,late⟩)
            have tu : T u := by
              intro x sx ex
              have := q.inj (ex.trans same)
              subst x
              exact ou
            have nt : ¬T (a z) := fun e => (e z sz same.symm).1 rfl
            exact (tl _ _).mpr (Or.inr ⟨iff_of_false lu late,(bt _ _).mpr (Or.inl ⟨tu,nt⟩)⟩)
          have zc : q.pos z < q.pos C := by omega
          apply push _ (soloDead h (loss z sz) (one z sz)) dot.1
          intro u w
          rcases w with rfl|w
          · exact ⟨show pre r C u by rw [eq]; exact Or.inr ⟨zc,by omega⟩,delay u (beforeOut h (own u sz))⟩
          · exact ⟨show pre r C u by rw [eq]; exact Or.inr ⟨Nat.lt_trans w.1 zc,by have := w.1; unfold pre at this; omega⟩,
              delay u w.2⟩
        · apply push _ dot.2 (soloLive h (loss z sz) (one z sz))
          intro u w
          rcases w with rfl|w
          · exact ⟨Or.inl (sep z sz),beforeOut h cy⟩
          have uu : U u := by rw [← eq]; exact w.1
          exact ⟨uu.imp (fun f => f.1 z sz after) (fun f => Nat.lt_of_lt_of_le f.2 after),
            fun g => by subst u; exact Nat.lt_irrefl _ w.2,fun g => Nat.lt_asymm w.2 (ht _ _ g)⟩
      have base : raises M C (cap J (cup K (pre q C))) :=
        Rank.smaller (fun _ w => Or.inl w) ih
      have wide := project h (jk n) k (jc n) (I := cap J (cup K (pre q C)))
        (fun _ w => ⟨w.1,Or.inl w.2⟩) (fun _ w => w.1) base
      have sub (u : α) (w : U u) (e : L u) : cup (cap J (cup K (pre q C))) K u :=
        e.imp_left fun f => ⟨f,w.elim And.right (fun m => Or.inr m.1)⟩
      apply push _ d.2.2.2 wide
      intro u w
      rcases w with rfl|w
      · exact sub _ uy first
      · exact sub _ (by rw [← eq]; exact w.2)
          (((tl _ _).mp w.1).elim And.left (fun f => f.1.mpr first))
  exact lc.2 (Rank.smaller (fun _ w => Or.inr ⟨w,w⟩) (live (q.pos C) (Nat.le_refl _)))

end
end LinearMatroid.TwoSuspects
