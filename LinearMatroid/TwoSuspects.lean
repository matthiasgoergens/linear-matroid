import LinearMatroid.SelfWitness

/-! A Hall obstruction cannot have just two columns. -/
namespace LinearMatroid.TwoSuspects
open Classical InversionMatch SwapComponents ExchangeCover ExchangeSaturation SelfWitness
noncomputable section
variable {α : Type} {M : Rank α} {p q : Order α} {P F : α → α → Prop}
  {A B C a b x : α} {I J K : Mask α}

def pre (q : Order α) (x : α) : Mask α := fun v => q.pos v < q.pos x
def out (F : α → α → Prop) (x : α) : Mask α := fun v => v ≠ x ∧ ¬ F x v

theorem idealOut (h : Setup M p q P F) (x : α) : ideal F (out F x) := by
  intro i j e v
  exact ⟨fun eq => v.2 (eq ▸ e),fun g => v.2 (h.trans _ _ _ g e)⟩

theorem weaker (h : Setup M p q P F) (i : ideal F I) : ideal P I :=
  fun a b e => i a b (h.sub _ _ e)

theorem pq (h : Setup M p q P F) (x : α) : ideal P (pre q x) :=
  fun _ _ e l => Nat.lt_trans (h.hq _ _ e) l

theorem front {R : α → α → Prop} (hp : respects R p) (hi : ideal R I) :
    ∃ t : Order α, respects R t ∧ ∀ i j, t.pos i < t.pos j ↔
      (I i ∧ ¬ I j) ∨ ((I i ↔ I j) ∧ p.pos i < p.pos j) := by
  let s := fun i => if I i then 0 else 1
  have c (i : α) : s i < 2 := by unfold s; grind
  refine ⟨refineOrder p s 2 c,keyOrder p s 2 c hp ?_,?_⟩
  · intro i j e
    have := hi i j e
    unfold s; grind
  · intro i j
    have := p.bound i
    have := p.bound j
    by_cases u : I i <;> by_cases v : I j <;> simp [refineOrder,s,u,v] <;> omega

theorem prefixOrder (h : Setup M p q P F) (i : ideal P I) (v : avail P I x) :
    ∃ r : Order α, respects P r ∧ pre r x = I := by
  have j : ideal P (add x I) := by
    intro a b e w
    rcases w with rfl|w
    · exact Or.inr (v.2 a e)
    · exact Or.inr (i a b e w)
  obtain ⟨t,ht,tie⟩ := front h.hq j
  obtain ⟨r,hr,eq⟩ := front ht i
  refine ⟨r,hr,?_⟩
  funext y
  simp only [pre,eq,tie,add]
  have := v.1
  apply propext
  grind

theorem push (hi : Sub I J) (e : ¬raises M x I) : ¬raises M x J :=
  fun w => e (Rank.smaller hi w)

theorem extend (e : ¬raises M a I) (f : ¬raises M x (add a I)) : ¬raises M x I := by
  have := M.step a (add x I)
  have eq : add a (add x I) = add x (add a I) := by funext v; simp [add,or_left_comm]
  rw [eq] at this
  unfold raises at *
  omega

theorem localBit (h : Setup M p q P F) (i : ideal F I) (v : avail F I x) :
    raises M x I ↔ win M p x := by
  have j : ideal F (add x I) := by
    intro a b e w
    rcases w with rfl|w
    · exact Or.inr (v.2 a e)
    · exact Or.inr (i a b e w)
  obtain ⟨t,ht,tie⟩ := front h.hp j
  obtain ⟨r,hr,eq⟩ := front ht i
  have cut : pre r x = I := by
    funext y
    simp only [pre,eq,tie,add]
    have := v.1
    apply propext
    grind
  rw [← h.fixed r hr x,← cut]
  rfl

/-- Two F ideals meet modularly, even with an arbitrary partial prefix
between their intersection and the first ideal. -/
theorem project (h : Setup M p q P F) (j : ideal F J) (k : ideal F K)
    (xj : J x) (l : Sub (cap J K) I) (u : Sub I J) (w : raises M x I) :
    raises M x (cup I K) := by
  let D := fun (n : Nat) (v : α) => K v ∧ p.pos v < n
  suffices ∀ n, raises M x (cup I (D n)) by
    exact Rank.smaller (fun v e => e.imp_right (fun f => ⟨f,p.bound v⟩)) (this p.size)
  intro n
  induction n with
  | zero =>
    exact Rank.smaller (fun v e => e.elim id (fun f => False.elim (Nat.not_lt_zero _ f.2))) w
  | succ n ih =>
    by_cases has : ∃ y, p.pos y = n ∧ K y ∧ ¬J y
    · obtain ⟨y,hy,ky,ny⟩ := has
      have iD : ideal F (D n) := fun a b e d =>
        ⟨k _ _ e d.1,Nat.lt_trans (h.hp a b e) d.2⟩
      have v : avail F (D n) y := ⟨fun e => by have := e.2; omega,
        fun a e => ⟨k _ _ e ky,hy ▸ h.hp a y e⟩⟩
      have eq := (localBit h iD v).trans (localBit h (idealsCup j iD)
        (x := y) ⟨fun e => e.elim ny v.1,fun a e => Or.inr (v.2 a e)⟩).symm
      have same : cup I (D (n+1)) = add y (cup I (D n)) := by
        funext a
        have inj : p.pos a = n → a = y := fun e => p.inj (e.trans hy.symm)
        apply propext
        unfold cup add D
        grind
      rw [same]
      by_cases b : raises M y (D n)
      · have e : raises M y (add x (cup I (D n))) := by
          apply Rank.smaller _ (eq.mp b)
          intro a m
          rcases m with rfl|m
          · exact Or.inl xj
          · exact m.imp_left (u _)
        have := M.step y (cup I (D n))
        have comm : add y (add x (cup I (D n))) = add x (add y (cup I (D n))) := by
          funext a; simp [add,or_left_comm]
        unfold raises at *
        rw [comm] at e
        omega
      · have no := push (J := cup I (D n)) (fun _ t => Or.inr t) b
        exact Classical.byContradiction fun f => extend no f ih
    · apply Rank.smaller _ ih
      intro a e
      rcases e with e|⟨ka,lt⟩
      · exact Or.inl e
      by_cases ja : J a
      · exact Or.inl (l _ ⟨ja,ka⟩)
      · exact Or.inr ⟨ka,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) (fun e => has ⟨a,e,ka,ja⟩)⟩


abbrev Loss (M : Rank α) (p q : Order α) (x : α) := ExchangeSaturation.extra M p q x
abbrev Solo (M : Rank α) (p q : Order α) (P F : α → α → Prop) (x a : α) :=
  ∀ y, hit M p q P F x y → y = a

theorem lastDot (h : Setup M p q P F) (loss : Loss M p q x)
    (one : Solo M p q P F x a) {t : Order α} (ht : respects F t)
    (delay : ∀ v, out F a v → t.pos v < t.pos a) : meetDot M t q x a := by
  have e : Loss M t q x := ⟨(h.fixed t ht x).mpr loss.1,loss.2⟩
  obtain ⟨y,d⟩ := existsMeet e
  obtain ⟨u,f,l⟩ := inside h ht loss d
  have eq := one u f
  subst u
  by_cases ay : y = a
  · exact ay ▸ d
  have g : F a y := Classical.byContradiction fun v => Nat.not_lt_of_ge l (delay y ⟨ay,v⟩)
  obtain ⟨_,no,w,_,rev⟩ := legal (fun i j r => ht i j (h.sub i j r)) h.hq e d
  have eq := one y ⟨fun u => no ((h.fixed t ht y).mpr u),w,rev,h.trans x a y f.2.2.2 g⟩
  exact eq ▸ d

theorem pivot (h : Setup M p q P F) (wx : win M p x)
    (i : ideal P I) (v : avail P I x) (d : ¬raises M x I)
    (one : ∀ y, ¬win M p y → edge M P x y → I y → F x y → y = a) :
    I a ∧ raises M a (cap I (out F a)) ∧
    ¬raises M a (add x (cap I (out F a))) ∧
    ¬raises M x (add a (cap I (out F a))) := by
  obtain ⟨r,hr,eq⟩ := prefixOrder h i v
  have e : Loss M p r x := ⟨wx,by change ¬raises M x (pre r x); rw [eq]; exact d⟩
  have h' : Setup M p r P F := { h with hq := hr }
  have no : ¬out F a a := fun g => g.1 rfl
  obtain ⟨t,ht,s⟩ := front h.hp (idealOut h a)
  have l : ∀ w, out F a w → t.pos w < t.pos a := fun w f => (s w a).mpr (Or.inl ⟨f,no⟩)
  have g := lastDot h' e (a := a) (fun y b => one y b.1 b.2.1
      (show I y by rw [← eq]; exact b.2.2.1) b.2.2.2) ht l
  have cut : meet t r (t.pos a) (r.pos x) = cap I (out F a) := by
    rw [← eq]
    funext w
    apply propext
    refine ⟨fun u => ⟨u.2,?_,?_⟩,fun u => ⟨l w u.2,u.1⟩⟩
    · intro same; subst w; exact Nat.lt_irrefl _ u.1
    · intro aw; exact Nat.lt_asymm u.1 (ht _ _ aw)
  have f := (flip g).2.2
  have swap : meet r t (r.pos x) (t.pos a) = meet t r (t.pos a) (r.pos x) :=
    by funext w; exact propext and_comm
  rw [swap,cut] at f
  have b := g.2.2.2
  rw [cut] at b
  exact ⟨by rw [← eq]; exact g.2.1,f.1,f.2,b⟩

theorem availPre (h : Setup M p q P F) (x : α) : avail P (pre q x) x :=
  ⟨Nat.lt_irrefl _,fun _ e => h.hq _ _ e⟩

theorem soloDead (h : Setup M p q P F) (loss : Loss M p q x)
    (one : Solo M p q P F x a) :
    ¬raises M a (add x (cap (pre q x) (out F a))) :=
  (pivot h loss.1 (pq h x) (availPre h x) loss.2
    (fun y n g t r => one y ⟨n,g,t,r⟩)).2.2.1

theorem soloLive (h : Setup M p q P F) (loss : Loss M p q x)
    (one : Solo M p q P F x a) :
    raises M a (cap (cup (out F x) (pre q x)) (out F a)) := by
  have i := idealsCup (weaker h (idealOut h x)) (pq h x)
  have v : avail P (cup (out F x) (pre q x)) x :=
    ⟨fun u => u.elim (fun e => e.1 rfl) (availPre h x).1,fun _ e => Or.inr (h.hq _ _ e)⟩
  exact (pivot h loss.1 i v (push (fun _ u => Or.inr u) loss.2)
    (fun y n g t r => one y ⟨n,g,t.resolve_left (fun f => f.2 r),r⟩)).2.1

/-- Put the common successors of B and C last. At most one row can
drop there when the only shared hit is b. -/
theorem localLoss (h : Setup M p q P F) (lb : Loss M p q B) (lc : Loss M p q C)
    (ne : B ≠ C) (ob : Solo M p q P F B b)
    (shared : ∀ y, hit M p q P F C y → F B y → y = b)
    (bc : hit M p q P F C b) :
    ¬raises M C (cap (pre q C) (cup (out F B) (out F C))) := by
  let I := cup (out F B) (out F C)
  obtain ⟨t,ht,s⟩ := front h.hp (idealsCup (idealOut h B) (idealOut h C))
  have eb : Loss M t q B := ⟨(h.fixed t ht B).mpr lb.1, lb.2⟩
  have ec : Loss M t q C := ⟨(h.fixed t ht C).mpr lc.1, lc.2⟩
  obtain ⟨y,d⟩ := existsMeet eb
  obtain ⟨u,g,l⟩ := inside h ht lb d
  have eq := ob u g
  subst u
  have nb : ¬I b := fun e => e.elim (fun w => w.2 g.2.2.2) (fun w => w.2 bc.2.2.2)
  have ny : ¬I y := fun e => Nat.not_lt_of_ge l ((s y b).mpr (Or.inl ⟨e,nb⟩))
  have tr : respects P t := fun i j e => ht i j (h.sub _ _ e)
  obtain ⟨_,n,e,_,rev⟩ := legal tr h.hq eb d
  have no : ¬win M p y := fun w => n ((h.fixed t ht y).mpr w)
  have fy : F B y := Classical.byContradiction fun f =>
    ny (Or.inl ⟨fun u => no (u.symm ▸ lb.1),f⟩)
  have yb := ob y ⟨no,e,rev,fy⟩
  subst y
  obtain ⟨z,w⟩ := existsMeet ec
  obtain ⟨_,n',e',_,rev'⟩ := legal tr h.hq ec w
  have no' : ¬win M p z := fun m => n' ((h.fixed t ht z).mpr m)
  have iz : I z := by
    apply Classical.byContradiction
    intro bad
    have bz : F B z := Classical.byContradiction fun f =>
      bad (Or.inl ⟨fun o => no' (o.symm ▸ lb.1),f⟩)
    have cz : F C z := Classical.byContradiction fun f =>
      bad (Or.inr ⟨fun o => no' (o.symm ▸ lc.1),f⟩)
    have eq := shared z ⟨no',e',rev',cz⟩ bz
    subst z
    exact ne (single (flip d) (flip w))
  apply push _ w.2.2.2
  intro i hi
  rcases hi with rfl|m
  · exact ⟨rev',iz⟩
  · exact ⟨m.2,((s i z).mp m.1).elim And.left (fun o => o.1.mpr iz)⟩

abbrev Two (M : Rank α) (p q : Order α) (P F : α → α → Prop) (a b x : α) :=
  ∀ y, hit M p q P F x y → y = a ∨ y = b

theorem crowded (h : Setup M p q P F)
    (la : Loss M p q A) (lb : Loss M p q B) (lc : Loss M p q C)
    (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C)
    (ta : Two M p q P F a b A) (tb : Two M p q P F a b B) (tc : Two M p q P F a b C)
    (ba : F B a) (bb : F B b) (ca : F C a) (cb : F C b) : False := by
  let I := cup (out F B) (out F C)
  let J := fun y => ∀ u, hit M p q P F A u → out F u y
  have ij : ideal F J := fun i j g v u w => idealOut h u i j g (v u w)
  obtain ⟨r,hr,e⟩ := front h.hp ij
  obtain ⟨t,ht,s⟩ := front hr (idealsCup (idealOut h B) (idealOut h C))
  have na : ¬ I a := fun v => v.elim (fun w => w.2 ba) (fun w => w.2 ca)
  have nb : ¬ I b := fun v => v.elim (fun w => w.2 bb) (fun w => w.2 cb)
  have tr : respects P t := fun i j w => ht i j (h.sub _ _ w)
  have force (x : α) (ex : Loss M p q x) (tx : Two M p q P F a b x)
      (sel : x = A ∨ x = B ∨ x = C) :
      ∃ y, meetDot M t q x y ∧ (y = a ∨ y = b) := by
    have ex' : Loss M t q x := ⟨(h.fixed t ht x).mpr ex.1,ex.2⟩
    obtain ⟨y,d⟩ := existsMeet ex'
    obtain ⟨u,f,l⟩ := inside h ht ex d
    have nu : ¬I u := (tx u f).elim (fun v => v.symm ▸ na) (fun v => v.symm ▸ nb)
    have ny : ¬I y := fun g => Nat.not_lt_of_ge l ((s y u).mpr (Or.inl ⟨g,nu⟩))
    obtain ⟨_,n,w,_,rev⟩ := legal tr h.hq ex' d
    have no : ¬win M p y := fun m => n ((h.fixed t ht y).mpr m)
    refine ⟨y,d,tx _ ⟨no,w,rev,?_⟩⟩
    apply Classical.byContradiction
    intro bad
    have yx : y ≠ x := fun z => no (z.symm ▸ ex.1)
    rcases sel with rfl|rfl|rfl
    · have ju : ¬J u := fun w => (w u f).1 rfl
      apply Nat.not_lt_of_ge l
      refine (s y u).mpr (Or.inr ⟨iff_of_false ny nu,(e y u).mpr (Or.inl ⟨?_,ju⟩)⟩)
      intro v m
      exact ⟨fun o => bad (o.symm ▸ m.2.2.2),fun z => bad (h.trans _ _ _ m.2.2.2 z)⟩
    · exact ny (Or.inl ⟨yx,bad⟩)
    · exact ny (Or.inr ⟨yx,bad⟩)
  obtain ⟨u,d,u'⟩ := force A la ta (Or.inl rfl)
  obtain ⟨v,f,v'⟩ := force B lb tb (Or.inr (Or.inl rfl))
  obtain ⟨w,g,w'⟩ := force C lc tc (Or.inr (Or.inr rfl))
  have diff {i j y z : α} (m : i ≠ j) (e : meetDot M t q i y)
      (n : meetDot M t q j z) : y ≠ z := by
    rintro rfl
    exact m (single (flip e) (flip n))
  have := diff ab d f
  have := diff ac d g
  have := diff bc f g
  grind

theorem triangle (h : Setup M p q P F)
    (la : Loss M p q A) (lb : Loss M p q B) (lc : Loss M p q C)
    (ac : A ≠ C) (bc : B ≠ C) (ab : q.pos A < q.pos B)
    (oa : Solo M p q P F A a) (ob : Solo M p q P F B b)
    (ca : hit M p q P F C a) (cb : hit M p q P F C b)
    (both : ∀ y, hit M p q P F C y → y = a ∨ y = b) : False := by
  obtain ⟨y,d⟩ := existsMeet lb
  obtain ⟨u,g,_⟩ := inside h h.hp lb d
  have eq := ob u g
  subst u
  have ba : ¬F B a := fun e => crowded h la lb lc (fun f => Nat.lt_irrefl _ (f ▸ ab)) ac bc
    (fun y f => Or.inl (oa y f)) (fun y f => Or.inr (ob y f)) both
    e g.2.2.2 ca.2.2.2 cb.2.2.2
  have nb : ¬ F B C := fun e => ba (h.trans _ _ _ e ca.2.2.2)
  have jc : out F B C := ⟨bc.symm,nb⟩
  have j := idealOut h B
  have k := idealOut h C
  have o := weaker h (idealOut h a)
  have av := availPre h C
  have va : out F a C := by
    have := h.hp _ _ ca.2.2.2
    exact ⟨fun e => by subst a; omega,fun e => Nat.lt_asymm this (h.hp _ _ e)⟩
  have vb : ¬out F B b := by
    obtain ⟨y,d⟩ := existsMeet lb
    obtain ⟨u,g,_⟩ := inside h h.hp lb d
    have := ob u g
    subst u
    exact fun w => w.2 g.2.2.2
  have w := localLoss h lb lc bc (fun y hy => ob y hy)
    (fun y g e => (both y g).resolve_left (fun v => ba (v ▸ e))) cb
  have earlier : q.pos A < q.pos C := by
    apply Nat.lt_of_not_ge
    intro rev
    have lt := Nat.lt_of_le_of_ne rev (fun eq => ac (q.inj eq.symm))
    have av' : avail P (cap (pre q C) (cup (out F B) (out F C))) C :=
      ⟨fun f => av.1 f.1,fun i e => ⟨av.2 i e,Or.inl (j i C (h.sub i C e) jc)⟩⟩
    have g := pivot h lc.1 (idealsCap (pq h C) (weaker h (idealsCup j k))) av' w
      (a := a) (fun y n e t f => (both y ⟨n,e,t.1,f⟩).resolve_right
        (fun eq => by subst y; exact t.2.elim vb (fun m => m.2 f)))
    apply push _ g.2.2.1 (soloLive h la oa)
    intro i m
    rcases m with rfl|m
    · exact ⟨Or.inr lt,va⟩
    · exact ⟨Or.inr (Nat.lt_trans m.1.1 lt),m.2⟩
  let I := cap (out F B) (cup (out F C) (pre q C))
  have hi : ideal P I := idealsCap (weaker h j) (idealsCup (weaker h k) (pq h C))
  have vi : avail P I C :=
    ⟨fun m => m.2.elim (fun z => z.1 rfl) av.1,
      fun i e => ⟨j i C (h.sub i C e) jc,Or.inr (av.2 i e)⟩⟩
  have loss : ¬raises M C I := by
    intro live
    have g := project h j k jc (I := I) (fun _ m => ⟨m.1,Or.inl m.2⟩) (fun _ m => m.1) live
    apply w
    apply Rank.smaller _ g
    exact fun _ m => m.2.imp_left (fun u => ⟨u,Or.inr m.1⟩)
  have ia := pivot h lc.1 hi vi loss (a := a) (fun y n e t f =>
    (both y ⟨n,e,t.2.resolve_left (fun m => m.2 f),f⟩).resolve_right
      (fun eq => vb (eq ▸ t.1)))
  let U := cap (cup I (pre q A)) (out F a)
  have iu : ideal P U := idealsCap (idealsCup hi (pq h A)) o
  have vu : avail P U C :=
    ⟨fun m => m.1.elim vi.1 (fun v => Nat.lt_asymm earlier v),
      fun i e => ⟨Or.inl (vi.2 i e),o i C e va⟩⟩
  have dead : ¬raises M C U := by
    apply extend (a := a)
    · apply push _ (soloDead h la oa)
      intro i m
      rcases m with eqi|m
      · subst i; obtain ⟨y,d⟩ := existsMeet la
        obtain ⟨z,f,_⟩ := inside h h.hp la d
        have eq := oa z f
        subst z
        have af := h.hp _ _ f.2.2.2
        have ao : out F a A := ⟨fun e => by subst a; omega,
          fun e => Nat.lt_asymm af (h.hp _ _ e)⟩
        exact ⟨Or.inl ⟨⟨fun e => by subst A; omega,fun e => ba (h.trans _ _ _ e f.2.2.2)⟩,
          Or.inr earlier⟩,ao⟩
      · exact ⟨Or.inr m.1,m.2⟩
    · exact push (fun _ m => m.imp_right (fun t => ⟨Or.inl t.1,t.2⟩)) ia.2.2.2
  have ub := pivot h lc.1 iu vu dead (a := b) (by
    intro y n e t f
    have cheap : pre q C y := t.1.elim (fun i => i.2.resolve_left (fun m => m.2 f))
      (fun l => Nat.lt_trans l earlier)
    exact (both y ⟨n,e,cheap,f⟩).resolve_left t.2.1)
  have co : out F b C := by
    have := h.hp _ _ cb.2.2.2
    exact ⟨fun e => by subst b; omega,fun e => Nat.lt_asymm this (h.hp _ _ e)⟩
  apply push _ ub.2.2.1 (soloLive h lb ob)
  intro i m
  rcases m with rfl|m
  · exact ⟨Or.inl jc,co⟩
  · exact ⟨m.1.1.imp (fun i => i.1) (fun l => Nat.lt_trans l ab),m.2⟩

theorem twoColumns (h : Setup M p q P F)
    (la : Loss M p q A) (lb : Loss M p q B) (lc : Loss M p q C)
    (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C)
    (ta : Two M p q P F a b A) (tb : Two M p q P F a b B)
    (tc : Two M p q P F a b C) : False := by
  let full := fun x => hit M p q P F x a ∧ hit M p q P F x b
  have cases' (x : α) (w : Two M p q P F a b x) :
      full x ∨ Solo M p q P F x a ∨ Solo M p q P F x b := by
    by_cases l : hit M p q P F x a
    · by_cases r : hit M p q P F x b
      · exact Or.inl ⟨l,r⟩
      · exact Or.inr (Or.inl fun y e => (w y e).resolve_right (fun f => r (f ▸ e)))
    · exact Or.inr (Or.inr fun y e => (w y e).resolve_left (fun f => l (f ▸ e)))
  have dbl {i j k : α} (li : Loss M p q i) (lj : Loss M p q j) (lk : Loss M p q k)
      (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (ti : Two M p q P F a b i) (tj : Two M p q P F a b j) (tk : Two M p q P F a b k)
      (fj : full j) (fk : full k) : False :=
    crowded h li lj lk ij ik jk ti tj tk fj.1.2.2.2 fj.2.2.2.2 fk.1.2.2.2 fk.2.2.2.2
  have mix {i j k : α} (li : Loss M p q i) (lj : Loss M p q j) (lk : Loss M p q k)
      (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (oi : Solo M p q P F i a) (oj : Solo M p q P F j b)
      (fk : full k) (tk : Two M p q P F a b k) : False := by
    rcases Nat.lt_or_gt_of_ne (show q.pos i ≠ q.pos j from fun e => ij (q.inj e)) with l|l
    · exact triangle h li lj lk ik jk l oi oj fk.1 fk.2 tk
    · exact triangle h lj li lk jk ik l oj oi fk.2 fk.1 (fun y e => (tk y e).symm)
  have u {i j z : α} (li : Loss M p q i) (lj : Loss M p q j)
      (ij : i ≠ j) (si : Solo M p q P F i z) (sj : Solo M p q P F j z) : False :=
    ij (uniqueHit h li lj si sj)
  rcases cases' A ta with fa|fa|fa <;>
    rcases cases' B tb with fb|fb|fb <;>
    rcases cases' C tc with fc|fc|fc
  · exact dbl lc la lb ac.symm bc.symm ab tc ta tb fa fb
  · exact dbl lc la lb ac.symm bc.symm ab tc ta tb fa fb
  · exact dbl lc la lb ac.symm bc.symm ab tc ta tb fa fb
  · exact dbl lb la lc ab.symm bc ac tb ta tc fa fc
  · exact u lb lc bc fb fc
  · exact mix lb lc la bc ab.symm ac.symm fb fc fa ta
  · exact dbl lb la lc ab.symm bc ac tb ta tc fa fc
  · exact mix lc lb la bc.symm ac.symm ab.symm fc fb fa ta
  · exact u lb lc bc fb fc
  · exact dbl la lb lc ab ac bc ta tb tc fb fc
  · exact u la lc ac fa fc
  · exact mix la lc lb ac ab bc.symm fa fc fb tb
  · exact u la lb ab fa fb
  · exact u la lb ab fa fb
  · exact u la lb ab fa fb
  · exact mix la lb lc ab ac bc fa fb fc tc
  · exact u la lc ac fa fc
  · exact u lb lc bc fb fc
  · exact dbl la lb lc ab ac bc ta tb tc fb fc
  · exact mix lc la lb ac.symm bc.symm ab fc fa fb tb
  · exact u la lc ac fa fc
  · exact mix lb la lc ab.symm bc ac fb fa fc tc
  · exact u lb lc bc fb fc
  · exact u la lc ac fa fc
  · exact u la lb ab fa fb
  · exact u la lb ab fa fb
  · exact u la lb ab fa fb

end
end LinearMatroid.TwoSuspects
