import LinearMatroid.VirtualSplit
import LinearMatroid.SwapShore

/-! Exact conditional greedy membership from two orders on proxy keys. -/
namespace LinearMatroid.VirtualRange
open InversionMatch OrderRepair
variable {α : Type}

def rev (p : Order α) : Order α where
  size := p.size
  pos x := p.size - 1 - p.pos x
  bound x := by have := p.bound x; omega
  inj := by
    intro x y h
    have := p.bound x
    have := p.bound y
    apply p.inj
    omega

theorem backwards (p : Order α) (x y : α) :
    (rev p).pos x < (rev p).pos y ↔ p.pos y < p.pos x := by
  have := p.bound x
  have := p.bound y
  simp only [rev]
  omega

/-- H is the exterior. Only the relative order off H is fixed. -/
def agrees (P : α → α → Prop) (H : Mask α) (p q : Order α) :=
  (∀ x y, P x y → q.pos x < q.pos y) ∧
  ∀ x y, ¬H x → ¬H y → (p.pos x < p.pos y ↔ q.pos x < q.pos y)

variable {P : α → α → Prop} {H : Mask α} {p q : Order α}

theorem reverseAgree (h : agrees P H p q) :
    agrees (flip P) H (rev p) (rev q) :=
  ⟨fun x y e => (backwards q x y).mpr (h.1 y x e), by
    intro x y a b
    rw [backwards, backwards, h.2 y x b a]⟩

theorem early (A : Anchors P p H) (t : Order α)
    (tr : ∀ x y z, P x y → P y z → P x z)
    (topo : ∀ x y, P x y → t.pos x < t.pos y)
    (safe : ∀ x y, P x y → p.pos x < p.pos y) :
    agrees P H p (virtual A t) ∧
    ∀ w, agrees P H p w → ∀ x, ¬H x → ∀ y,
      w.pos y < w.pos x → (virtual A t).pos y < (virtual A t).pos x := by
  have fix := fun {x} (h : ¬H x) => fixed A (fun a b e _ _ => safe a b e) h
  have mono (x y : α) (a : ¬H x) (b : ¬H y) (e : p.pos x < p.pos y) :
      (virtual A t).pos x < (virtual A t).pos y :=
    block A t (by rw [fix a, fix b]; omega)
  refine ⟨⟨respects A t tr topo, fun x y a b => ⟨mono x y a b,?_⟩⟩,?_⟩
  · intro e
    rcases Nat.lt_trichotomy (p.pos x) (p.pos y) with l|l|l
    · exact l
    · cases p.inj l
      exact (Nat.lt_irrefl _ e).elim
    · exact (Nat.lt_asymm e (mono y x b a l)).elim
  intro w h x a y e
  apply block
  rw [fix a]
  rcases A.attained y with z|⟨u,b,d,z⟩
  · omega
  have lt : w.pos u < w.pos x := by
    rcases d with rfl|r
    · exact e
    · exact Nat.lt_trans (h.1 u y r) e
  have := (h.2 u x b a).mpr lt
  omega

/-- The two simulated orders attain both endpoints simultaneously. -/
theorem endpoints (M : Rank α) (A : Anchors P p H)
    (B : Anchors (flip P) (rev p) H) (t : Order α)
    (tr : ∀ x y z, P x y → P y z → P x z)
    (topo : ∀ x y, P x y → t.pos x < t.pos y)
    (safe : ∀ x y, P x y → p.pos x < p.pos y) :
    let lo := virtual A t
    let hi := rev (virtual B (rev t))
    agrees P H p lo ∧ agrees P H p hi ∧
    ∀ w, agrees P H p w → ∀ x, ¬H x →
      (win M lo x → win M w x) ∧ (win M w x → win M hi x) := by
  obtain ⟨l,f⟩ := early A t tr topo safe
  obtain ⟨r,g⟩ := early B (rev t) (fun x y z a b => tr z y x b a)
    (fun x y e => (backwards t x y).mpr (topo y x e))
    (fun x y e => (backwards p x y).mpr (safe y x e))
  refine ⟨l,⟨fun x y e => (backwards _ x y).mpr (r.1 y x e),?_⟩,?_⟩
  · intro x y a b
    rw [backwards, ← r.2 y x b a, backwards]
  intro w h x a
  refine ⟨fun e => Rank.smaller (f w h x a) e, fun e => Rank.smaller ?_ e⟩
  intro y b
  have lt := (backwards _ y x).mp b
  rcases Nat.lt_trichotomy (w.pos y) (w.pos x) with c|c|c
  · exact c
  · cases w.inj c
    exact (Nat.lt_irrefl _ lt).elim
  · exact (Nat.lt_asymm lt (g (rev w) (reverseAgree h) x a y
      ((backwards w y x).mpr c))).elim

/-- A local chain of inclusive downsets fixes the proxy order in
advance, even when the actual maxima of distinct sets coincide. -/
theorem publicChain (A : Anchors P p H) (t : Order α) {x y : α}
    (before : t.pos x < t.pos y)
    (nested : ∀ z, ¬H z → z = x ∨ P z x → z = y ∨ P z y) :
    (virtual A t).pos x < (virtual A t).pos y := by
  have le : A.a x ≤ A.a y := by
    rcases A.attained x with e|⟨z,h,d,e⟩
    · omega
    rw [e]
    exact A.upper y z h (nested z h d)
  rcases Nat.eq_or_lt_of_le le with eq|lt
  · change code A t x < code A t y
    unfold code
    rw [eq]
    exact Nat.add_lt_add_left before _
  exact block A t lt

open SwapComponents

/-- Only the exterior neighbours of the requested core need a virtual
chain. Other exterior labels cannot enter its local matroid. -/
theorem boundary {M : Rank α} {Q : α → α → Prop} {D C : Mask α}
    (ext : ∀ u v, P u v → Q u v)
    (tr : ∀ a b c, Q a b → Q b c → Q a c) (irr : ∀ a, ¬ Q a a)
    (xs : List α) (ord : order Q xs) (nd : xs.Nodup) (full : ∀ a, a ∈ xs)
    (chain : ∀ u v, D u → D v → u ≠ v → Q u v ∨ Q v u)
    (away : ∀ u, C u → ¬D u)
    (cut : ∀ u v, C u → edge M P u v → C v ∨ D v) :
    ∃ (B : Mask α) (N : Rank α), Sub C B ∧ (∀ x, B x → C x ∨ D x) ∧
      ∀ w : Order α, (∀ u v, Q u v → w.pos u < w.pos v) →
      ∀ x, C x → (InversionMatch.win M w x ↔
        let T := fun y => w.pos y < w.pos x ∧ B y
        N.r T < N.r (add x T)) := by
  have piece (u v : α) (a : ¬D u) (b : ¬D v) (e : edge M P u v) : C u ↔ C v :=
    ⟨fun c => (cut u v c e).resolve_right b,
     fun c => (cut v u c (SwapShore.flip e)).resolve_right a⟩
  have cl := SwapShore.separated ext tr irr xs ord full
    (fun _ _ h e => SwapShore.independent chain h e) piece
  obtain ⟨N,_,eq,_,_⟩ := decompose cl irr xs ord nd full
  have incl : Sub C (SwapShore.shore M Q D C) := fun x c => .inl ⟨away x c,c⟩
  refine ⟨_,N,incl,fun _ h => h.imp And.right And.left,?_⟩
  intro w ok x c
  exact (eq (fun y => w.pos y < w.pos x)
    (fun a b e l => Nat.lt_trans (ok a b e) l)
    x ⟨Nat.lt_irrefl _,fun a e => ok a x e⟩ (incl x c)).symm

end LinearMatroid.VirtualRange
