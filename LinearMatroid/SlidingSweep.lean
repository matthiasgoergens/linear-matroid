import LinearMatroid.StarSweep

/-! Allow the auxiliary ideal to grow from one centre to the next. -/
namespace LinearMatroid.TwoSuspects
open Classical InversionMatch SwapComponents ExchangeCover ExchangeSaturation SelfWitness
noncomputable section
variable {α : Type} {M : Rank α} {p q : Order α} {P F : α → α → Prop}
  {S T B : Mask α} {a : α → α}

/-- The two sides of a trigger square, written without an auxiliary order. -/
def squareAt (M : Rank α) (c y : α) (D : Mask α) :=
  raises M y D ∧ ¬raises M y (add c D)

def corner (p q : Order α) (J K : Mask α) (c y : α) : Mask α :=
  cap (cap J (cup K (pre q c))) (cup K (pre p y))

theorem findCorner (h : Setup M p q P F) {c : α} {J K : Mask α}
    (j : ideal F J) (k : ideal F K) (jc : J c) (kc : ¬ K c)
    (wc : win M p c) (dead : ¬ raises M c (cap J (cup K (pre q c)))) :
    ∃ y, ¬win M p y ∧ edge M P c y ∧ pre q c y ∧ J y ∧ ¬ K y ∧ pre p y c ∧
      squareAt M c y (corner p q J K c y) := by
  have i := idealsCap (weaker h j) (idealsCup (weaker h k) (pq h c))
  have v : avail P (cap J (cup K (pre q c))) c :=
    ⟨fun e => e.2.elim kc (Nat.lt_irrefl _),
      fun x e => ⟨j _ _ (h.sub _ _ e) jc,Or.inr (h.hq _ _ e)⟩⟩
  obtain ⟨r,hr,eq⟩ := prefixOrder h i v
  obtain ⟨t,ht,te⟩ := front h.hp k
  have l : Loss M t r c := ⟨(h.fixed t ht c).mpr wc,
    by change ¬raises M c (pre r c); rwa [eq]⟩
  obtain ⟨y,d⟩ := existsMeet l
  obtain ⟨_,no,g,_,rev⟩ := legal (fun i v w => ht i v (h.sub _ _ w)) hr l d
  have ny : ¬ win M p y := fun w => no ((h.fixed t ht y).mpr w)
  have nk : ¬ K y := fun w => Nat.lt_asymm d.1 ((te y c).mpr (Or.inl ⟨w,kc⟩))
  have u : cap J (cup K (pre q c)) y := by rw [← eq]; exact rev
  have cy := ((te c y).mp d.1).elim (fun e => False.elim (kc e.1)) And.right
  refine ⟨y,ny,g,u.2.resolve_left nk,u.1,nk,cy,?_⟩
  have cut : meet r t (r.pos c) (t.pos y) = corner p q J K c y := by
    unfold corner
    rw [← eq]
    funext w
    apply propext
    simp only [meet,pre,cap,cup,te,nk]
    grind
  rw [← cut]
  exact (flip d).2.2

/-- Independently produced squares cannot collide if the ideals are nested. -/
theorem noCollision {J K L : Mask α} {c d y : α}
    (jc : J c) (cy : pre p y c) (cd : pre q d c) (kl : Sub K L)
    (u : squareAt M c y (corner p q J K c y))
    (v : squareAt M d y (corner p q J L d y)) : False := by
  apply push _ u.2 v.1
  intro w e
  rcases e with rfl|e
  · exact ⟨⟨jc,Or.inr cd⟩,Or.inr cy⟩
  · exact ⟨⟨e.1.1,e.1.2.imp (kl _) (fun l => Nat.lt_trans l cd)⟩,e.2.imp_left (kl _)⟩

/-- A partner needs a centre predecessor at least as dear as the charged
centre. There is no constraint on partners with only earlier predecessors. -/
theorem slidingSweep (h : Setup M p q P F)
    (rows : ∀ d, T d → win M p d)
    (loss : ∀ x, S x → Loss M p q x)
    (one : ∀ x, S x → Solo M p q P F x (a x))
    (tri : ∀ x z, S x → S z → F x (a z) → q.pos x ≤ q.pos z)
    (sep : ∀ x c, S x → T c → out F x c)
    (paid : ∀ c y d, T c → ¬win M p y → edge M P c y → pre q c y →
      T d → F d y → q.pos c ≤ q.pos d → B y)
    (privateHit : ∀ x y, S x → B y → F x y → ∃ z, S z ∧ y = a z) :
    ∃ D : α → α → Prop,
      (∀ c, T c → Loss M p q c → ∃ y, D c y) ∧
      (∀ c d y, D c y → D d y → c = d) ∧
      ∀ c y, D c y → B y ∧ edge M P c y ∧ pre q c y ∧ (∀ x, S x → y ≠ a x) ∧
        ∃ d, T d ∧ F d y ∧ q.pos c ≤ q.pos d := by
  let J := outsideRows F q S 0
  let K := fun c => outsideRows F q T (q.pos c)
  have j : ideal F J := fun i v e w x sx l => idealOut h x i v e (w x sx l)
  have jc (c : α) (tc : T c) : J c := fun x sx _ => sep x c sx tc
  have k (c : α) : ideal F (K c) := fun i v e w x sx l => idealOut h x i v e (w x sx l)
  have kc (c : α) (tc : T c) : ¬ K c c := fun w => (w c tc (Nat.le_refl _)).1 rfl
  have later (c y : α) (ny : ¬ win M p y) (nk : ¬ K c y) : ∃ d, T d ∧ F d y ∧ q.pos c ≤ q.pos d := by
    apply Classical.byContradiction
    intro bad
    exact nk fun d td l => ⟨fun e => ny (e.symm ▸ rows d td),fun f => bad ⟨d,td,f,l⟩⟩
  have bill (c y : α) (tc : T c) (ny : ¬win M p y) (g : edge M P c y)
      (l : pre q c y) (nk : ¬ K c y) : B y := by
    obtain ⟨d,td,f,w⟩ := later c y ny nk
    exact paid c y d tc ny g l td f w
  let D := fun c y => T c ∧ ¬win M p y ∧ edge M P c y ∧ pre q c y ∧
    J y ∧ ¬ K c y ∧ pre p y c ∧ squareAt M c y (corner p q J (K c) c y)
  have diff (c d y : α) (u : D c y) (v : D d y) (lt : q.pos c < q.pos d) : False := by
    have kl : Sub (K c) (K d) := fun _ w x tx e => w x tx (Nat.le_trans (Nat.le_of_lt lt) e)
    exact noCollision (jc c u.1) u.2.2.2.2.2.2.1 lt kl u.2.2.2.2.2.2.2 v.2.2.2.2.2.2.2
  refine ⟨D,?_,?_,?_⟩
  · intro c tc lc
    have dead : ¬ raises M c (cap J (cup (K c) (pre q c))) := by
      apply preserveLoss h lc loss one (fun x sx => sep x c sx tc) tri (k c) (kc c tc)
      intro y ny g l nk nj
      apply Classical.byContradiction
      intro bad
      exact nj fun x sx _ => ⟨fun u => ny (u.symm ▸ (loss x sx).1),
        fun f => bad (privateHit x y sx (bill c y tc ny g l nk) f)⟩
    obtain ⟨y,w⟩ := findCorner h j (k c) (jc c tc) (kc c tc) lc.1 dead
    exact ⟨y,tc,w⟩
  · intro c d y u v
    exact q.inj (Nat.le_antisymm (Nat.le_of_not_gt (diff d c y v u))
      (Nat.le_of_not_gt (diff c d y u v)))
  rintro c y ⟨tc,ny,g,l,jy,nk,_⟩
  refine ⟨bill c y tc ny g l nk,g,l,?_,later c y ny nk⟩
  intro x sx eq
  obtain ⟨v,f⟩ := existsMeet (loss x sx)
  obtain ⟨z,m,_⟩ := inside h h.hp (loss x sx) f
  exact (jy x sx (Nat.zero_le _)).2 (by rw [eq,← one x sx z m]; exact m.2.2.2)

open WitnessCut

/-- A test on the selected rows, with no reference to which rows actually
lose. Each singleton group reserves one label in B. -/
theorem slidingCount (h : Setup M p q P F) (xs ys : List α) (nd : xs.Nodup)
    (labels : ∀ y, B y → y ∈ ys)
    (one : ∀ x, S x → Solo M p q P F x (a x))
    (pool : ∀ x, S x → B (a x))
    (priv : ∀ x y, S x → B y → F x y → y = a x)
    (sep : ∀ x c, S x → T c → out F x c)
    (paid : ∀ c y d, T c → ¬win M p y → edge M P c y → pre q c y →
      T d → F d y → q.pos c ≤ q.pos d → B y) :
    count xs (fun x => (S x ∨ T x) ∧ Loss M p q x) ≤ count ys B := by
  let R := fun x => S x ∧ Loss M p q x
  let U := fun x => T x ∧ Loss M p q x
  have same (x z : α) (rx : R x) (rz : R z) (e : a z = a x) : x = z :=
    uniqueHit h rx.2 rz.2 (one x rx.1) (fun y g => (one z rz.1 y g).trans e)
  have tri (x z : α) (rx : R x) (rz : R z) (f : F x (a z)) : q.pos x ≤ q.pos z :=
    Nat.le_of_eq (congrArg q.pos (same x z rx rz (priv x _ rx.1 (pool z rz.1) f)))
  obtain ⟨D,ex,inj,bill⟩ := slidingSweep h (T := U) (B := B)
    (fun _ w => w.2.1) (fun _ w => w.2) (fun x w => one x w.1) tri
    (fun x c rx uc => sep x c rx.1 uc.1)
    (fun c y d uc ny g l ud => paid c y d uc.1 ny g l ud.1)
    (fun x y rx by' f => ⟨x,rx,priv x y rx.1 by' f⟩)
  refine injectCount (fun x y => (R x ∧ y = a x) ∨ D x y) _ _ xs ys nd ?_ ?_ ?_
  · rintro x ⟨sx|tx,e⟩
    · exact ⟨a x,Or.inl ⟨⟨sx,e⟩,rfl⟩⟩
    · obtain ⟨y,d⟩ := ex x ⟨tx,e⟩ e
      exact ⟨y,Or.inr d⟩
  · rintro x z y (⟨rx,e⟩|u) (⟨rz,f⟩|v)
    · exact same x z rx rz (f.symm.trans e)
    · exact False.elim ((bill z y v).2.2.2.1 x rx e)
    · exact False.elim ((bill x y u).2.2.2.1 z rz f)
    · exact inj x z y u v
  · intro x y w
    have by' : B y := w.elim (fun e => e.2.symm ▸ pool x e.1.1) (fun d => (bill x y d).1)
    exact ⟨labels y by',by'⟩

end
end LinearMatroid.TwoSuspects
