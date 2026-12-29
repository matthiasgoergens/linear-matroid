import LinearMatroid.SwapLink

/-! A globally maximal connected set of simultaneously available labels
has the same local greedy tests in every admissible context. -/
namespace LinearMatroid.ConnectedAntichain
open SwapComponents SwapLink
variable {α : Type} {M : Rank α} {p : α → α → Prop} {A I J : Mask α}

def context (p : α → α → Prop) (A I : Mask α) :=
  ideal p I ∧ ∀ x, A x → avail p I x

def join (I T : Mask α) : Mask α := fun x => I x ∨ T x

def pair (M : Rank α) (I A : Mask α) (x y : α) :=
  A x ∧ A y ∧ x ≠ y ∧ ∃ T, Sub T A ∧ ¬ T x ∧ ¬ T y ∧
    wins M x (join I T) ∧ ¬ wins M x (add y (join I T))

def conn (M : Rank α) (I A : Mask α) :=
  ∀ B : Mask α, (∀ x y, pair M I A x y → (B x ↔ B y)) →
    ∀ x y, A x → A y → (B x ↔ B y)

def maximal (M : Rank α) (p : α → α → Prop) (A : Mask α) :=
  ∀ I y, context p (add y A) I → ¬ A y → ¬ conn M I (add y A)

theorem extend {y : α} (out : ¬ A y)
    (old : conn M I A ∨ conn M (add y I) A)
    {x : α} (cross : pair M I (add y A) x y) : conn M I (add y A) := by
  intro B same
  have ax := cross.1.resolve_left cross.2.2.1
  have h : ∀ u v, A u → A v → (B u ↔ B v) := by
    rcases old with c|c
    · apply c B
      rintro u v ⟨a,b,n,T,s,f,g,w,l⟩
      exact same u v ⟨.inr a,.inr b,n,T,fun z e => .inr (s z e),f,g,w,l⟩
    · apply c B
      rintro u v ⟨a,b,n,T,s,f,g,w,l⟩
      have e : join (add y I) T = join I (add y T) := by
        funext z; simp [join,add,or_left_comm,or_assoc]
      rw [e] at w l
      exact same u v ⟨.inr a,.inr b,n,add y T,fun z q => q.imp_right (s z),
        by unfold add; grind,by unfold add; grind,w,l⟩
  have all (u : α) (au : add y A u) : B u ↔ B x := by
    rcases au with rfl|a
    · exact (same _ _ cross).symm
    exact h u x a ax
  exact fun u v a b => (all u a).trans (all v b).symm

def agrees (M : Rank α) (A I J : Mask α) :=
  ∀ x, A x → ∀ T, Sub T A → ¬ T x →
    (wins M x (join I T) ↔ wins M x (join J T))

theorem one {y : α} (mx : maximal M p A) (ctx : context p (add y A) I)
    (out : ¬ A y) (old : conn M I A ∨ conn M (add y I) A) :
    agrees M A I (add y I) := by
  intro x ax T s f
  have e : join (add y I) T = add y (join I T) := by
    funext z; simp [join,add,or_assoc]
  rw [e]
  refine ⟨fun w => ?_,fun w => Rank.smaller (fun _ a => Or.inr a) w⟩
  apply Classical.byContradiction; intro no
  exact mx I y ctx out (extend out old (x:=x)
    ⟨.inr ax,.inl rfl,by grind,T,fun z a => .inr (s z a),f,fun a => out (s y a),w,no⟩)

theorem transfer (a : agrees M A I J) : conn M I A ↔ conn M J A := by
  have eq : pair M I A = pair M J A := by
    funext x y
    apply propext
    unfold pair
    by_cases hx : A x <;> by_cases hy : A y <;> simp only [hx,hy,false_and,true_and]
    refine and_congr_right fun ne => exists_congr fun T => ?_
    refine and_congr_right fun s => and_congr_right fun f => and_congr_right fun g => ?_
    have h := a x hx (add y T) (fun z u => u.elim (fun e => e.symm ▸ hy) (s z))
      (fun u => u.elim ne f)
    have e (D : Mask α) : join D (add y T) = add y (join D T) := by
      funext z; simp [join,add,or_left_comm]
    rw [e,e] at h
    exact and_congr (a x hx T s f) (not_congr h)
  unfold conn
  rw [eq]

theorem path (mx : maximal M p A) (irr : ∀ v, ¬ p v v)
    (i : context p A I) (xs : List α) (ord : order p xs)
    (j : context p A J) (sub : Sub I J) (ins : ∀ v, J v → ¬ I v → v ∈ xs)
    (c : conn M I A ∨ conn M J A) : agrees M A I J := by
  induction xs generalizing J with
  | nil =>
    simp at ins
    have e : J = I := funext fun v => propext ⟨ins v,sub v⟩
    subst J
    exact fun _ _ _ _ _ => Iff.rfl
  | cons v vs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    by_cases diff : J v ∧ ¬ I v
    · let D := erase J v
      have m : ∀ t, D t → ¬I t → t ∈ vs := fun t d n =>
        (List.mem_cons.mp (ins t d.1 n)).resolve_left d.2
      have di := peel j.1 (y:=v) (fun t u n e => first t
        (m t ⟨u,n⟩ (fun k => diff.2 (i.1 v t e k))) e)
      have ad : Sub I D := fun t u => ⟨sub t u,fun e => diff.2 (e ▸ u)⟩
      have dc : context p A D := ⟨di,fun x a =>
        ⟨fun u => (j.2 x a).1 u.1,fun t e => ad t ((i.2 x a).2 t e)⟩⟩
      have dv : avail p D v :=
        ⟨fun u => u.2 rfl,fun t e => ⟨j.1 t v e diff.1,fun eq => irr v (eq ▸ e)⟩⟩
      have ctx : context p (add v A) D := by
        refine ⟨di,?_⟩
        rintro x (rfl|a)
        · exact dv
        exact dc.2 x a
      have step : conn M D A ∨ conn M J A → agrees M A D J := by
        rw [← show add v D = J by funext t; unfold D erase add; grind]
        exact one mx ctx (fun a => (j.2 v a).1 diff.1)
      specialize ih tail dc ad m
      have both : agrees M A I D ∧ agrees M A D J := by
        rcases c with h|h
        · have u := ih (.inl h)
          exact ⟨u,step (.inl ((transfer u).mp h))⟩
        · have u := step (.inr h)
          exact ⟨ih (.inr ((transfer u).mpr h)),u⟩
      exact fun x a T s f => (both.1 x a T s f).trans (both.2 x a T s f)
    · exact ih tail j sub (fun t u n =>
        (List.mem_cons.mp (ins t u n)).resolve_left (by grind)) c

theorem invariant (mx : maximal M p A) (irr : ∀ v, ¬ p v v)
    (xs : List α) (ord : order p xs) (full : ∀ x, x ∈ xs)
    (i : context p A I) (j : context p A J) (c : conn M I A) : agrees M A I J := by
  let U := join I J
  have u : context p A U := by
    refine ⟨fun x y e h => h.imp (i.1 x y e) (j.1 x y e),fun x a => ?_⟩
    exact ⟨fun h => h.elim (i.2 x a).1 (j.2 x a).1, fun t e => .inl ((i.2 x a).2 t e)⟩
  have a := path mx irr i xs ord u (fun _ h => .inl h) (fun x _ _ => full x) (.inl c)
  have b := path mx irr j xs ord u (fun _ h => .inr h) (fun x _ _ => full x)
    (.inr ((transfer a).mp c))
  exact fun x ax T s f => (a x ax T s f).trans (b x ax T s f).symm

theorem flip {x y : α} (e : pair M I A x y) : pair M I A y x := by
  obtain ⟨ax,ay,n,T,s,f,g,w,l⟩ := e
  refine ⟨ay,ax,Ne.symm n,T,s,g,f,?_⟩
  let D := join I T
  have eq : add y (add x D) = add x (add y D) := by funext t; simp [add,or_left_comm]
  have h := M.step y (add x D)
  rw [eq] at h
  have := M.step y D
  unfold wins at *
  change M.r D < M.r (add x D) at w
  change ¬ M.r (add y D) < M.r (add x (add y D)) at l
  change M.r D < M.r (add y D) ∧ ¬ M.r (add x D) < M.r (add y (add x D))
  rw [eq]
  omega

theorem partner {x y : α} (c : conn M I A) (a : A x) (b : A y) (n : x ≠ y) :
    ∃ z, pair M I A x z := by
  apply Classical.byContradiction; intro no
  have h : x = x ↔ y = x := by
    refine c (fun t => t = x) ?_ x y a b
    intro u v e
    constructor
    · rintro rfl
      exact (no ⟨_,e⟩).elim
    · rintro rfl
      exact (no ⟨_,flip e⟩).elim
  exact n (h.mp rfl).symm

/-- J is the actual prefix just before x. -/
theorem extremes (mx : maximal M p A) (irr : ∀ v, ¬ p v v)
    (xs : List α) (ord : order p xs) (full : ∀ x, x ∈ xs)
    (i : context p A I) (c : conn M I A) {x y : α}
    (a : A x) (b : A y) (n : x ≠ y) (j : ideal p J) (v : avail p J x) :
    ((∀ z, A z → ¬ J z) → wins M x J) ∧
    ((∀ z, A z → z ≠ x → J z) → ¬ wins M x J) := by
  constructor
  · intro first
    have u : context p A (join I J) :=
      ⟨fun z t e h => h.imp (i.1 z t e) (j z t e),fun z az =>
        ⟨fun h => h.elim (i.2 z az).1 (first z az),fun t e => .inl ((i.2 z az).2 t e)⟩⟩
    have d := (transfer (invariant mx irr xs ord full i u c)).mp c
    obtain ⟨_,_,_,_,_,_,_,_,w,_⟩ := partner d a b n
    exact Rank.smaller (fun _ h => Or.inl (Or.inr h)) w
  · intro last win
    let D : Mask α := fun z => I z ∧ J z
    have u : context p A D := by
      refine ⟨fun z t e h => ⟨i.1 z t e h.1,j z t e h.2⟩,fun z az =>
        ⟨fun h => (i.2 z az).1 h.1,fun t e => ⟨(i.2 z az).2 t e,?_⟩⟩⟩
      by_cases h : z = x
      · subst z; exact v.2 t e
      exact j t z e (last z az h)
    have d := (transfer (invariant mx irr xs ord full i u c)).mp c
    obtain ⟨z,_,az,nz,T,s,f,_,_,l⟩ := partner d a b n
    apply l
    refine Rank.smaller ?_ win
    rintro t (rfl|h|h)
    · exact last _ az (Ne.symm nz)
    · exact h.2
    exact last t (s _ h) (by intro eq; exact f (eq ▸ h))


/-- A change of partner in a walk always takes place within a connected
three-label restriction. -/
theorem triple {x y z : α} (t : turn M p x y z) :
    ∃ I A, context p A I ∧ conn M I A ∧ A x ∧ A y ∧ A z := by
  obtain ⟨I,i,a,b,c,xy,xz,yz,w,l,s⟩ := t
  let T : Mask α := fun u => u = x ∨ u = y ∨ u = z
  refine ⟨I,T,⟨i,?_⟩,?_,.inl rfl,.inr (.inl rfl),.inr (.inr rfl)⟩
  · rintro u (rfl|rfl|rfl) <;> assumption
  intro B same
  have h : pair M I T x y ∧ pair M I T x z := by
    have eq : add y (add z I) = add z (add y I) := by funext v; simp [add,or_left_comm]
    by_cases k : wins M x (add y I)
    · have e (v : α) : join I (fun u => u = v) = add v I := by
        funext t; simp [join,add,or_comm]
      refine ⟨⟨.inl rfl,.inr (.inl rfl),xy,fun u => u = z,?_,xz,yz,?_⟩,
        ⟨.inl rfl,.inr (.inr rfl),xz,fun u => u = y,?_,xy,Ne.symm yz,?_⟩⟩
      · exact fun _ u => .inr (.inr u)
      · rw [e]; exact ⟨s.mp k,l⟩
      · exact fun _ u => .inr (.inl u)
      · rw [e,← eq]; exact ⟨k,l⟩
    · have e : join I (fun _ => False) = I := by funext t; simp [join]
      refine ⟨⟨.inl rfl,.inr (.inl rfl),xy,fun _ => False,fun _ f => f.elim,
        id,id,?_⟩,⟨.inl rfl,.inr (.inr rfl),xz,fun _ => False,fun _ f => f.elim,id,id,?_⟩⟩
      · rw [e]; exact ⟨w,k⟩
      · rw [e]; exact ⟨w,mt s.mpr k⟩
  have all (u : α) (e : T u) : B x ↔ B u := by
    rcases e with rfl|rfl|rfl
    · rfl
    · exact same _ _ h.1
    · exact same _ _ h.2
  exact fun u v a b => (all u a).symm.trans (all v b)

/-- Once all simultaneous connected sets are monochromatic on pairs,
incident edges share a colour, hence so do all edges on a path. -/
theorem monochrome {β : Type} (colour : α → α → β)
    (mono : ∀ I A, context p A I → conn M I A →
      ∀ x y z, A x → A y → A z → x ≠ y → x ≠ z → colour x y = colour x z)
    (tr : ∀ a b c, p a b → p b c → p a c) (irr : ∀ v, ¬p v v)
    (xs : List α) (ord : order p xs) (full : ∀ x, x ∈ xs)
    {x y z : α} (e : edge M p x y) (f : edge M p x z) :
    colour x y = colour x z := by
  have h : localLink M p x (fun u => colour x y = colour x u) := by
    intro u v t
    obtain ⟨D,T,i,c,a,b,d⟩ := triple t
    obtain ⟨_,_,_,_,_,n,m,_⟩ := t
    change colour x y = colour x u ↔ colour x y = colour x v
    rw [mono D T i c x u v a b d n m]
  exact (localConnected tr h irr xs ord full e f).mp rfl

end LinearMatroid.ConnectedAntichain
