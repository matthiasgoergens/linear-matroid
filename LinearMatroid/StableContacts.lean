import Std

/-! Component colour costs for matched intervals. See STABLE_CONTACTS.md. -/
namespace LinearMatroid.StableContacts
variable {α : Type}
abbrev SetP (α : Type) := α → Prop
def Sub (X Y : SetP α) := ∀ i, X i → Y i
variable (E : α → α → Prop)
def Near (i j : α) := E i j ∨ E j i
def Side (b : Bool) (j i : α) := if b then E i j else E j i

/-- Arbitrary column or row tests, with the same family throughout. -/
def Tree : Nat → SetP α → Prop
  | 0, X => ∃ i, X i
  | k+1, X => ∃ b j, Tree k (fun i => X i ∧ Side E b j i) ∧
                      Tree k (fun i => X i ∧ ¬ Side E b j i)

/-- Start at a and extend through X, excluding the closed neighbourhood
of each old endpoint from all steps after its successor. -/
def Long : Nat → SetP α → α → Prop
  | 0, _, _ => True
  | k+1, X, a => ∃ b, X b ∧ a ≠ b ∧ Near E a b ∧
      Long k (fun i => X i ∧ ¬ Near E a i) b

def Conn (C : SetP α) := ∀ D, Sub D C → (∃ i, D i) → (∃ i, C i ∧ ¬ D i) →
    ∃ b d, C b ∧ ¬ D b ∧ D d ∧ Near E b d

/-- Interface for the minimum number of colours with stabbed components.
The last law selects a maximum-cost component, even on disconnected sets. -/
structure Cost (L U : α → Nat) (c : SetP α → Nat) : Prop where
  refl : ∀ i, E i i
  edge : ∀ i j, E i j → L i ≤ U j
  empty : ∀ X, (∀ i, ¬ X i) → c X = 0
  cover : ∀ X Y Z, (∀ i, X i → Y i ∨ Z i) → c X ≤ c Y + c Z
  stab : ∀ X p, (∀ i, X i → L i ≤ p ∧ p ≤ U i) → c X ≤ 1
  focus : ∀ X, 0 < c X → ∃ C, Sub C X ∧ Conn E C ∧ c X ≤ c C ∧
    ∀ b d, X b → C d → Near E b d → C b

variable {E} {L U : α → Nat} {c : SetP α → Nat}

private theorem grow (h : Cost E L U c) (X : SetP α) (q : Nat)
    (localCost : ∀ a, X a → c (fun i => X i ∧ Near E a i) ≤ q)
    (k : Nat) (C : SetP α) (s : Sub C X) (con : Conn E C)
    (a : α) (ax : X a) (start : ∃ d, C d ∧ Near E a d)
    (big : q*k < c C) : Long E k C a := by
  induction k generalizing C a with
  | zero => trivial
  | succ k ih =>
    let Y := fun i => C i ∧ ¬ Near E a i
    have cv := h.cover C (fun i => X i ∧ Near E a i) Y (by
      intro i ci
      by_cases z : Near E a i
      · exact .inl ⟨s i ci,z⟩
      · exact .inr ⟨ci,z⟩)
    have := localCost a ax
    rw [Nat.mul_succ] at big
    have pos : q*k < c Y := by omega
    obtain ⟨D,sub,cd,le,closed⟩ := h.focus Y (by omega)
    have ne : ∃ i, D i := by
      apply Classical.byContradiction
      intro no
      have := h.empty D (fun i d => no ⟨i,d⟩)
      omega
    obtain ⟨v,vc,av⟩ := start
    obtain ⟨b,d,bc,bd,dd,link⟩ := con D (fun i di => (sub i di).1) ne
      ⟨v,vc,fun dv => (sub v dv).2 av⟩
    have ab : Near E a b := Classical.byContradiction fun no =>
      bd (closed b d ⟨bc,no⟩ dd link)
    have diff : a ≠ b := fun eq => (sub d dd).2 (eq ▸ link)
    have recPath := ih D (fun i di => s i (sub i di).1) cd b (s b bc)
      ⟨d,dd,link⟩ (by omega)
    refine ⟨b,bc,diff,ab,?_⟩
    suffices lift : ∀ m (A B : SetP α) x, Sub A B → Long E m A x → Long E m B x from
      lift k D Y b sub recPath
    intro m
    induction m with
    | zero => intros; trivial
    | succ m step =>
      intro A B x incl path
      obtain ⟨y,ya,xy,e,tail⟩ := path
      exact ⟨y,incl y ya,xy,e,step _ _ y (fun i hi => ⟨incl i hi.1,hi.2⟩) tail⟩

private theorem least (P : α → Prop) (f : α → Nat) (x : α) (hx : P x) :
    ∃ y, P y ∧ ∀ z, P z → f y ≤ f z := by
  by_cases smaller : ∃ z, P z ∧ f z < f x
  · obtain ⟨z, hz, lt⟩ := smaller
    exact least P f z hz
  exact ⟨x, hx, fun z hz => Nat.le_of_not_lt fun lt => smaller ⟨z, hz, lt⟩⟩
termination_by f x

def bound (p : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 2*(bound p k + 1) + 2*bound p k*p

theorem colours (h : Cost E L U c) (p n : Nat) (cap : ∀ i, L i ≤ n)
    (short : ∀ X a, X a → ¬ Long E p X a)
    (k : Nat) (X : SetP α) (no : ¬ Tree E k X) : c X ≤ bound p k := by
  induction k generalizing X with
  | zero =>
    rw [h.empty X (fun i xi => no ⟨i,xi⟩)]
    exact Nat.zero_le _
  | succ k ih =>
    let q := bound p k
    let heavy := fun b j => X j ∧ Tree E k (fun i => X i ∧ Side E b j i)
    have pay (b : Bool) : c (heavy b) ≤ q+1 := by
      by_cases ex : ∃ i, heavy b i
      · obtain ⟨x,hx⟩ := ex
        obtain ⟨j,⟨_,yes⟩,best⟩ := least (heavy b) (if b then U else fun i => n - L i) x hx
        have small := ih (fun i => X i ∧ ¬ Side E b j i) (fun t => no ⟨b,j,yes,t⟩)
        have one := h.stab (fun i => heavy b i ∧ Side E b j i) (if b then U j else L j)
          (by
            intro i hi
            have ord := best i hi.1
            have e := hi.2
            cases b <;> simp [Side] at e ord ⊢
            · have := cap i
              have := cap j
              have := h.edge j i e
              omega
            · exact ⟨h.edge i j e,ord⟩)
        have := h.cover (heavy b) (fun i => X i ∧ ¬ Side E b j i)
            (fun i => heavy b i ∧ Side E b j i) (by
          intro i hi
          by_cases e : Side E b j i
          · exact .inr ⟨hi,e⟩
          · exact .inl ⟨hi.1,e⟩)
        unfold q
        omega
      · rw [h.empty _ (fun i hi => ex ⟨i,hi⟩)]
        omega
    let R := fun i => X i ∧ ¬ heavy true i ∧ ¬ heavy false i
    have loc (a : α) (ra : R a) : c (fun i => R i ∧ Near E a i) ≤ 2*q := by
      have u := ih (fun i => X i ∧ Side E true a i) (fun t => ra.2.1 ⟨ra.1,t⟩)
      have v := ih (fun i => X i ∧ Side E false a i) (fun t => ra.2.2 ⟨ra.1,t⟩)
      have := h.cover (fun i => R i ∧ Near E a i)
        (fun i => X i ∧ Side E true a i) (fun i => X i ∧ Side E false a i)
        (fun _ hi => hi.2.elim (fun e => .inr ⟨hi.1.1,e⟩) (fun e => .inl ⟨hi.1.1,e⟩))
      unfold q
      omega
    have rest : c R ≤ 2*q*p := by
      apply Nat.le_of_not_gt
      intro big
      obtain ⟨C,s,con,le,_⟩ := h.focus R (by omega)
      have ne : ∃ i, C i := by
        apply Classical.byContradiction
        intro neg
        have := h.empty C (fun i ci => neg ⟨i,ci⟩)
        omega
      obtain ⟨a,ca⟩ := ne
      exact short C a ca (grow h R (2*q) loc p C s con a (s a ca)
        ⟨a,ca,.inl (h.refl a)⟩ (by omega))
    have cv := h.cover X (fun i => heavy true i ∨ heavy false i) R (by
      intro i xi
      by_cases a : heavy true i
      · exact .inl (.inl a)
      by_cases b : heavy false i
      · exact .inl (.inr b)
      exact .inr ⟨xi,a,b⟩)
    have := h.cover (fun i => heavy true i ∨ heavy false i) (heavy true) (heavy false)
      (fun _ e => e)
    have := pay true
    have := pay false
    rw [bound]
    unfold q at *
    omega
end LinearMatroid.StableContacts

namespace LinearMatroid.StableContacts
open Classical
variable {α : Type} {E : α → α → Prop} {L U : α → Nat}

/-- Give every vertex a colour and price. An edge within a colour
forces equal prices, so a connected monochromatic set is stabbed. -/
def Paint (E : α → α → Prop) (L U : α → Nat) (X : SetP α) (k : Nat) :=
  ∃ f g : α → Nat, (∀ i, X i → f i < k ∧ L i ≤ g i ∧ g i ≤ U i) ∧
    ∀ i j, X i → X j → E i j → f i = f j → g i = g j

private theorem combine {X Y Z : SetP α} {m n k : Nat}
    (cv : ∀ i, X i → Y i ∨ Z i)
    (hy : Paint E L U Y m) (hz : Paint E L U Z n)
    (a b : Nat → Nat)
    (ha : ∀ i, i < m → a i < k) (hb : ∀ i, i < n → b i < k)
    (ia : ∀ i j, a i = a j → i = j) (ib : ∀ i j, b i = b j → i = j)
    (sep : ∀ i j, Y i → Z j → Near E i j → ∀ x y, x < m → y < n → a x ≠ b y) :
    Paint E L U X k := by
  obtain ⟨f,g,r,s⟩ := hy
  obtain ⟨u,v,t,w⟩ := hz
  refine ⟨fun i => if Y i then a (f i) else b (u i), fun i => if Y i then g i else v i, ?_, ?_⟩
  · intro i xi
    by_cases yi : Y i
    · simp only [ite_eq_left yi]
      exact ⟨ha _ (r i yi).1,(r i yi).2⟩
    · simp only [ite_eq_right yi]
      have zi := (cv i xi).resolve_left yi
      exact ⟨hb _ (t i zi).1,(t i zi).2⟩
  · intro i j xi xj e eq
    by_cases yi : Y i <;> by_cases yj : Y j <;> simp only [yi,yj,ite_true,ite_false] at eq ⊢
    · exact s i j yi yj e (ia _ _ eq)
    · have zj := (cv j xj).resolve_left yj
      exact False.elim (sep i j yi zj (.inl e) _ _ (r i yi).1 (t j zj).1 eq)
    · have zi := (cv i xi).resolve_left yi
      exact False.elim (sep j i yj zi (.inr e) _ _ (r j yj).1 (t i zi).1 eq.symm)
    · exact w i j ((cv i xi).resolve_left yi) ((cv j xj).resolve_left yj) e (ib _ _ eq)

private theorem addPaint {X Y Z : SetP α} {m n : Nat}
    (cv : ∀ i, X i → Y i ∨ Z i)
    (hy : Paint E L U Y m) (hz : Paint E L U Z n) : Paint E L U X (m+n) :=
  combine cv hy hz id (fun j => m+j) (by intros; simp; omega) (by intros; omega)
    (fun _ _ e => e) (by intros; omega) (by intros; simp; omega)

private theorem blank {X : SetP α} (none : ∀ i, ¬ X i) : Paint E L U X 0 :=
  ⟨fun _ => 0,fun _ => 0,fun i xi => False.elim (none i xi),
    fun i _ xi => False.elim (none i xi)⟩

private theorem available (ok : ∀ i, L i ≤ U i) (xs : List α)
    (X : SetP α) (incl : ∀ i, X i → i ∈ xs) : ∃ k, Paint E L U X k := by
  induction xs generalizing X with
  | nil => exact ⟨0,blank (fun i xi => by simpa using incl i xi)⟩
  | cons x xs ih =>
    obtain ⟨k,h⟩ := ih (fun i => i ∈ xs) (fun _ a => a)
    have hx : Paint E L U (fun i => i = x) 1 :=
      ⟨fun _ => 0,L,fun i _ => ⟨Nat.zero_lt_succ _,Nat.le_refl _,ok i⟩,
        fun _ _ a b _ _ => congrArg L (a.trans b.symm)⟩
    exact ⟨_,addPaint (fun i xi => List.mem_cons.mp (incl i xi)) hx h⟩

private noncomputable def size (X : SetP α) (xs : List α) := (xs.filter (fun i => decide (X i))).length

private theorem smaller {Y X : SetP α} (sub : Sub Y X) (xs : List α) :
    size Y xs ≤ size X xs ∧ (∀ i, i ∈ xs → X i → ¬ Y i → size Y xs < size X xs) := by
  induction xs with
  | nil => simp [size]
  | cons a xs ih =>
    have step (S : SetP α) : size S (a::xs) = size S xs + if S a then 1 else 0 := by
      by_cases s : S a <;> simp [size,s]
    rw [step,step]
    have := ih.1
    have := sub a
    constructor
    · split <;> split <;> first | omega | solve_by_elim
    intro i mem xi yi
    rcases List.mem_cons.mp mem with eq|m
    · subst i; simp [xi,yi]; omega
    have := ih.2 i m xi yi
    split <;> split <;> first | omega | solve_by_elim

private theorem extend {C : SetP α} (con : Conn E C) (b d : α) (cd : C d)
    (e : Near E b d) : Conn E (fun i => C i ∨ i = b) := by
  intro D sub ne out
  by_cases cut : ∃ i, C i ∧ D i
  · by_cases rest : ∃ i, C i ∧ ¬ D i
    · obtain ⟨v,w,cv,dv,⟨_,dw⟩,edge⟩ := con (fun i => C i ∧ D i)
        (fun _ h => h.1) cut (by
          obtain ⟨i,ci,di⟩ := rest
          exact ⟨i,ci,fun h => di h.2⟩)
      exact ⟨v,w,.inl cv,fun h => dv ⟨cv,h⟩,dw,edge⟩
    obtain ⟨i,ci,di⟩ := out
    have eq := ci.resolve_left (fun h => rest ⟨i,h,di⟩)
    subst i
    exact ⟨b,d,.inr rfl,di,Classical.byContradiction (fun h => rest ⟨d,cd,h⟩),e⟩
  obtain ⟨i,di⟩ := ne
  have eq := (sub i di).resolve_left (fun h => cut ⟨i,h,di⟩)
  subst i
  exact ⟨d,b,.inl cd,fun h => cut ⟨d,cd,h⟩,di,e.elim Or.inr Or.inl⟩

theorem colouring (xs : List α) (full : ∀ i, i ∈ xs)
    (refl : ∀ i, E i i) (edge : ∀ i j, E i j → L i ≤ U j)
    (p n : Nat) (cap : ∀ i, L i ≤ n)
    (short : ∀ X a, X a → ¬ Long E p X a)
    (k : Nat) (X : SetP α) (no : ¬ Tree E k X) :
    ∃ m, m ≤ bound p k ∧ Paint E L U X m := by
  have existsMin (Y : SetP α) : ∃ m, Paint E L U Y m ∧ ∀ z, Paint E L U Y z → m ≤ z := by
    obtain ⟨a,ha⟩ := available (E := E) (fun i => edge i i (refl i)) xs Y (fun i _ => full i)
    exact least (Paint E L U Y) id a ha
  let c := fun Y => Classical.choose (existsMin Y)
  have hc (Y : SetP α) : Paint E L U Y (c Y) ∧ ∀ z, Paint E L U Y z → c Y ≤ z := Classical.choose_spec (existsMin Y)
  have mono {A B : SetP α} (sub : Sub A B) : c A ≤ c B := by
    obtain ⟨f,g,r,s⟩ := (hc B).1
    exact (hc A).2 _ ⟨f,g,fun i a => r i (sub i a),
      fun i j a b => s i j (sub i a) (sub j b)⟩
  refine ⟨c X,colours (L := L) (U := U) ?_ p n cap short k X no,(hc X).1⟩
  refine ⟨refl,edge,fun Y emp => Nat.eq_zero_of_le_zero ((hc Y).2 _ (blank emp)),
    fun A B C cv => (hc A).2 _ (addPaint cv (hc B).1 (hc C).1),?_,?_⟩
  · intro Y t hit
    exact (hc Y).2 _ ⟨fun _ => 0,fun _ => t,fun i yi => ⟨Nat.zero_lt_succ _,hit i yi⟩,
      fun _ _ _ _ _ _ => rfl⟩
  intro Y pos
  obtain ⟨A,⟨ay,big⟩,minimal⟩ := least (fun A => Sub A Y ∧ c Y ≤ c A)
    (fun A => size A xs) Y ⟨fun _ h => h,Nat.le_refl _⟩
  have con : Conn E A := by
    intro D sub ne out
    apply Classical.byContradiction
    intro noEdge
    let B := fun i => A i ∧ ¬ D i
    have small (Z : SetP α) (s : Sub Z A) (i : α) (ai : A i) (zi : ¬ Z i) : c Z < c Y := by
      apply Nat.lt_of_not_ge
      intro ge
      exact Nat.not_lt_of_ge (minimal Z ⟨fun j z => ay j (s j z),ge⟩)
        ((smaller s xs).2 i (full i) ai zi)
    obtain ⟨i,ai,di⟩ := out
    obtain ⟨j,dj⟩ := ne
    have dlt := small D sub i ai di
    have blt := small B (fun _ h => h.1) j (sub j dj) (fun h => h.2 dj)
    have paint : Paint E L U A (max (c B) (c D)) :=
      combine (fun v av => (Classical.em (D v)).elim Or.inr (fun h => .inl ⟨av,h⟩))
        (hc B).1 (hc D).1 id id (by simp; intros; omega) (by simp; intros; omega)
        (fun _ _ e => e) (fun _ _ e => e)
        (fun v w bv dw e => False.elim (noEdge ⟨v,w,bv.1,bv.2,dw,e⟩))
    have := (hc A).2 _ paint
    omega
  obtain ⟨C,⟨ac,cy,cc⟩,best⟩ := least (fun C => Sub A C ∧ Sub C Y ∧ Conn E C)
    (fun C => size (fun i => ¬ C i) xs) A ⟨fun _ h => h,ay,con⟩
  refine ⟨C,cy,cc,Nat.le_trans big (mono ac),?_⟩
  intro b d yb cd link
  apply Classical.byContradiction
  intro neg
  have le := best (fun i => C i ∨ i = b) ⟨fun i h => .inl (ac i h),
    fun i h => h.elim (cy i) (fun eq => eq.symm ▸ yb), extend cc b d cd link⟩
  exact Nat.not_lt_of_ge le ((smaller (X := fun i => ¬ C i)
    (Y := fun i => ¬ (C i ∨ i = b)) (fun _ h e => h (.inl e)) xs).2 b (full b) neg
      (fun h => h (.inr rfl)))
end LinearMatroid.StableContacts
