import LinearMatroid.ChainThinning

namespace LinearMatroid.PackingComb
open ChainThinning
variable {α V : Type} {R Sep : α → α → Prop}

structure Comb (R Sep : α → α → Prop) (X : Region α) (m : Nat) (a b c d : Nat → α) : Prop where
  mem : ∀ i < m, X (a i) ∧ X (b i) ∧ X (c i) ∧ X (d i)
  ab : ∀ i < m, R (a i) (b i)
  cd : ∀ i < m, R (c i) (d i)
  next : ∀ i j, i < j → j < m → R (b i) (a j)
  same : ∀ i j, i ≤ j → j < m → R (b i) (c j)
  apart : ∀ i j, i < j → j < m → Sep (c i) (a j) ∧ Sep (c i) (c j)

theorem comb {X : Region α} (m : Nat) (tree : Tree R Sep (2*m+2) X) :
    ∃ a b c d, Comb R Sep X m a b c d := by
  induction m generalizing X with
  | zero =>
    cases tree with
    | @node z _ _ _ _ _ _ _ =>
      refine ⟨fun _ => z,fun _ => z,fun _ => z,fun _ => z,?_⟩
      constructor <;> intros <;> omega
  | succ m ih =>
    rw [show 2*(m+1)+2 = 2*m+2+1+1 by omega] at tree
    cases tree with
    | @node x _ _ _ left _ dx _ =>
      cases left with
      | @node y _ _ _ t u dy split =>
        obtain ⟨a,b,c,d,h⟩ := ih u
        cases t with
        | @node z _ _ _ q _ dz _ =>
          cases q with
          | @node w _ _ _ _ _ _ _ =>
            let push (i : α) (f : Nat → α) := fun j => match j with
              | 0 => i
              | j+1 => f j
            refine ⟨push x a,push y b,push z c,push w d,?_⟩
            constructor
            · intro i le
              cases i with
              | zero => exact ⟨.inl rfl,.inr (.inl (.inl rfl)),
                  .inr (.inl (.inr (.inl (.inl rfl)))),
                  .inr (.inl (.inr (.inl (.inr (.inl (.inl rfl))))))⟩
              | succ i =>
                obtain ⟨aa,bb,cc,dd⟩ := h.mem i (by omega)
                exact ⟨.inr (.inl (.inr (.inr aa))),.inr (.inl (.inr (.inr bb))),
                  .inr (.inl (.inr (.inr cc))),.inr (.inl (.inr (.inr dd)))⟩
            · intro i le
              cases i with
              | zero => exact dx y (.inl (.inl rfl))
              | succ i => exact h.ab i (by omega)
            · intro i le
              cases i with
              | zero => exact dz w (.inl (.inl rfl))
              | succ i => exact h.cd i (by omega)
            · intro i j lt le
              cases j with
              | zero => omega
              | succ j =>
                cases i with
                | zero => exact dy _ (.inr (h.mem j (by omega)).1)
                | succ i => exact h.next i j (by omega) (by omega)
            · intro i j lt le
              cases i with
              | zero =>
                cases j with
                | zero => exact dy z (.inl (.inl rfl))
                | succ j => exact dy _ (.inr (h.mem j (by omega)).2.2.1)
              | succ i =>
                cases j with
                | zero => omega
                | succ j => exact h.same i j (by omega) (by omega)
            · intro i j lt le
              cases j with
              | zero => omega
              | succ j =>
                cases i with
                | zero =>
                  have v := h.mem j (by omega)
                  exact ⟨split z _ (.inl rfl) v.1,split z _ (.inl rfl) v.2.2.1⟩
                | succ i => exact h.apart i j (by omega) (by omega)

def Touch (E : V → V → Prop) (x y : V) := x = y ∨ E x y

def Half (E : V → V → Prop) (m : Nat) :=
  ∃ x y : Nat → V, (∀ i j, i < m → j < m → x i ≠ y j ∧ (E (x i) (y j) ↔ i ≤ j)) ∧
    ∀ i j, i < j → j < m → x i ≠ x j ∧ y i ≠ y j

theorem stagger {E : V → V → Prop} {m n : Nat} (x y : Nat → V) (enough : 2*m ≤ n)
    (on : ∀ i j, i ≤ j → j < n → Touch E (x i) (y j))
    (off : ∀ i j, i < j → j < n → ¬ Touch E (x j) (y i))
    (apart : ∀ i j, i < j → j < n → ¬ Touch E (y j) (y i)) :
    Half E m := by
  refine ⟨fun i => x (2*i),fun i => y (2*i+1),?_,?_⟩
  · intro i j hi hj
    change x (2*i) ≠ y (2*j+1) ∧ (E (x (2*i)) (y (2*j+1)) ↔ i ≤ j)
    by_cases le : i ≤ j
    · have ne : x (2*i) ≠ y (2*j+1) := by
        intro eq
        have self := on (2*i) (2*i) (by omega) (by omega)
        rw [eq] at self
        exact apart (2*i) (2*j+1) (by omega) (by omega) self
      exact ⟨ne,iff_of_true ((on _ _ (by omega) (by omega)).resolve_left ne) le⟩
    · have neg := off (2*j+1) (2*i) (by omega) (by omega)
      exact ⟨fun eq => neg (.inl eq),iff_of_false (fun e => neg (.inr e)) le⟩
  intro i j lt le
  constructor
  · intro eq
    have pos := on (2*i) (2*i) (by omega) (by omega)
    change x (2*i) = x (2*j) at eq
    rw [eq] at pos
    exact off _ _ (by omega) (by omega) pos
  · exact fun eq => apart (2*i+1) (2*j+1) (by omega) (by omega) (.inl (Eq.symm eq))

inductive Walk (E : V → V → Prop) (Y : Region V) : V → V → Nat → Prop
  | start {x} : Y x → Walk E Y x x 0
  | step {x y z k} : Walk E Y x y k → E y z → Y z → Walk E Y x z (k+1)

def Diameter (E : V → V → Prop) (L : Nat) :=
  ∀ Y x y n, Walk E Y x y n → ∃ k ≤ L, Walk E Y x y k

theorem gap {E : V → V → Prop} {Y : Region V} {L : Nat}
    (short : Diameter E L) (piece : Nat → V → Prop)
    (cover : ∀ x, Y x → ∃ i, piece i x)
    (band : ∀ i j x y, piece i x → piece j y → Touch E x y → j ≤ i+1)
    {x y : V} {n m : Nat} (walk : Walk E Y x y n) (first : piece 0 x) (last : piece m y) :
    m ≤ L+1 := by
  obtain ⟨k,le,path⟩ := short _ _ _ _ walk
  suffices h : ∀ z t, Walk E Y x z t → ∀ j, piece j z → j ≤ t+1 from
    Nat.le_trans (h _ _ path _ last) (by omega)
  intro z t route
  induction route with
  | start => exact fun _ a => band _ _ _ _ first a (.inl rfl)
  | @step y z k r e _ ih =>
    intro j b
    have my : Y y := by cases r <;> assumption
    obtain ⟨i,a⟩ := cover y my
    have := ih i a
    have := band _ _ _ _ a b (.inr e)
    omega

theorem concat {E : V → V → Prop} {Y : Region V} {x y z : V} {m n : Nat}
    (a : Walk E Y x y m) (b : Walk E Y y z n) : ∃ t, Walk E Y x z t := by
  induction b with
  | start => exact ⟨_,a⟩
  | step _ e h ih =>
    obtain ⟨_,w⟩ := ih
    exact ⟨_,.step w e h⟩

/-- Short paths supplied for each ancestor pair. Padding may repeat
vertices. Incomparable subtrees are disjoint and anticomplete. -/
structure Paths (R Sep : α → α → Prop) (E : V → V → Prop) (B : Type) where
  v : α → V
  p : α → α → B → V
  first : ∀ i j, R i j → ∃ b, p i j b = v i
  last : ∀ i j, R i j → ∃ b, p i j b = v j
  travel : ∀ i j, R i j → ∀ Y : Region V, (∀ b, Y (p i j b)) →
    ∃ t, Walk E Y (v i) (v j) t
  separate : ∀ i j k l, Sep i k → R i j → R k l →
    ∀ b c, ¬ Touch E (p k l b) (p i j c)

variable {B : Type} {E : V → V → Prop}
theorem long {L : Nat} (short : Diameter E L) (p : Paths R Sep E B) (a : Nat → α)
    (steps : ∀ i ≤ L+2, R (a i) (a (i+1)))
    (far : ∀ i j, i+1 < j → j ≤ L+2 → ∀ b c,
      ¬ Touch E (p.p (a i) (a (i+1)) b) (p.p (a j) (a (j+1)) c)) : False := by
  let piece := fun i x => i ≤ L+2 ∧ ∃ b, p.p (a i) (a (i+1)) b = x
  let Y := fun x => ∃ i, piece i x
  have band (i j x y) (hx : piece i x) (hy : piece j y) (e : Touch E x y) : j ≤ i+1 := by
    obtain ⟨_,b,rfl⟩ := hx
    obtain ⟨le,c,rfl⟩ := hy
    exact Nat.le_of_not_gt (fun lt => far i j lt le b c e)
  have path (k : Nat) (le : k ≤ L+2) : ∃ t, Walk E Y (p.v (a 0)) (p.v (a (k+1))) t := by
    have next := p.travel _ _ (steps k le) Y (fun b => ⟨k,le,b,rfl⟩)
    induction k with
    | zero => exact next
    | succ k ih =>
      obtain ⟨_,w⟩ := ih (by omega) (p.travel _ _ (steps k (by omega)) Y
        (fun b => ⟨k,by omega,b,rfl⟩))
      obtain ⟨_,u⟩ := next
      exact concat w u
  obtain ⟨_,w⟩ := path (L+2) (by omega)
  have := gap short piece (fun _ h => h) band w
    ⟨by omega,p.first _ _ (steps 0 (by omega))⟩
    (m := L+2) ⟨by omega,p.last _ _ (steps _ (by omega))⟩
  omega

def Hit (p : Paths R Sep E B) (X : Region α) (r s : B) :=
  ∀ i j k l, X i → X j → X k → X l → R i j → R j k → R k l →
    Touch E (p.p i j r) (p.p k l s)

theorem positive (bits : List (B × B)) (all : ∀ x, x ∈ bits) (L m : Nat) :
    ∃ n, ∀ (α V : Type) (R Sep : α → α → Prop) (E : V → V → Prop),
      Order R Sep → (∀ i j k, R i j → R j k → R i k) →
      Diameter E L → ∀ p : Paths R Sep E B,
      ∀ X, Tree R Sep n X → ∃ Y r s, Tree R Sep m Y ∧ Hit p Y r s := by
  classical
  let t := 2*m+L+4
  obtain ⟨n,ok⟩ := many bits 4 (2*t+2)
  refine ⟨n,?_⟩
  intro α V R Sep E ord trans short p X tree
  let f : B × B → List α → Bool := fun b xs => match xs with
    | [i,j,k,l] => decide (Touch E (p.p i j b.1) (p.p k l b.2))
    | _ => false
  obtain ⟨Y,_,u,hom⟩ := ok α R Sep ord f X tree
  obtain ⟨a,b,c,d,h⟩ := comb t u
  have uniform (r s : B) : ∃ z : Bool, ∀ i j k l, Y i → Y j → Y k → Y l →
      R i j → R j k → R k l → (Touch E (p.p i j r) (p.p k l s) ↔ z = true) := by
    obtain ⟨z,hz⟩ := hom (r,s) (all _)
    refine ⟨z,?_⟩
    intro i j k l ai aj ak al ij jk kl
    have ik := trans _ _ _ ij jk
    have il := trans _ _ _ ik kl
    have jl := trans _ _ _ jk kl
    have e := hz [i,j,k,l] rfl (by
      simp [Chain,List.pairwise_cons,ai,aj,ak,al,ij,ik,il,jk,jl,kl])
    change decide (Touch E (p.p i j r) (p.p k l s)) = z at e
    simp [← e]
  apply Classical.byContradiction
  intro no
  have zero (r s : B) (i j k l) (ai : Y i) (aj : Y j) (ak : Y k) (al : Y l)
      (ij : R i j) (jk : R j k) (kl : R k l) : ¬ Touch E (p.p i j r) (p.p k l s) := by
    intro yes
    obtain ⟨z,w⟩ := uniform r s
    have one := (w _ _ _ _ ai aj ak al ij jk kl).mp yes
    obtain ⟨Z,sub,tz⟩ := truncate u (m := m) (by unfold t; omega)
    exact no ⟨Z,r,s,tz,fun a b c d ma mb mc md ab bc cd =>
      (w a b c d (sub a ma) (sub b mb) (sub c mc) (sub d md) ab bc cd).mpr one⟩
  have down (i j : Nat) (lt : i < j) (le : j < t) : R (a i) (a j) :=
    trans _ _ _ (h.ab i (by omega)) (h.next i j lt le)
  apply long short p a (fun i hi => down _ _ (by omega) (by unfold t; omega))
  intro i j lt le r s
  have lim : j+1 < t := by unfold t; omega
  exact zero r s _ _ _ _ (h.mem i (by omega)).1 (h.mem (i+1) (by omega)).1
    (h.mem j (by omega)).1 (h.mem (j+1) lim).1 (down _ _ (by omega) (by omega))
    (down _ _ lt (by omega)) (down _ _ (by omega) lim)

theorem bounded (bits : List (B × B)) (all : ∀ x, x ∈ bits) (L m : Nat) :
    ∃ n, ∀ (α V : Type) (R Sep : α → α → Prop) (E : V → V → Prop),
      Order R Sep → (∀ i j k, R i j → R j k → R i k) →
      Diameter E L → ¬ Half E m → Paths R Sep E B →
      ∀ X, ¬ Tree R Sep n X := by
  classical
  let t := 2*m+L+4
  obtain ⟨n,ok⟩ := positive bits all L (2*t+2)
  refine ⟨n,?_⟩
  intro α V R Sep E ord trans short no p X tree
  obtain ⟨Y,r,s,u,w⟩ := ok α V R Sep E ord trans short p X tree
  obtain ⟨a,b,c,d,h⟩ := comb t u
  apply no
  apply stagger (n := t) (fun i => p.p (a i) (b i) r) (fun j => p.p (c j) (d j) s)
    (by unfold t; omega)
  · intro i j le lt
    obtain ⟨ya,yb,_⟩ := h.mem i (by omega)
    obtain ⟨_,_,yc,yd⟩ := h.mem j lt
    exact w _ _ _ _ ya yb yc yd (h.ab _ (by omega)) (h.same i j le lt) (h.cd j lt)
  · intro i j le lt
    exact p.separate _ _ _ _ (h.apart i j le lt).1 (h.cd _ (by omega)) (h.ab _ lt) r s
  · intro i j le lt
    exact p.separate _ _ _ _ (h.apart i j le lt).2 (h.cd _ (by omega)) (h.cd _ lt) s s

private theorem trace {U : Region V} {x y : V} {n : Nat} (w : Walk E U x y n) :
    ∃ f : Nat → V, f 0 = x ∧ f n = y ∧ (∀ i, U (f i)) ∧
      ∀ Y : Region V, (∀ i ≤ n, Y (f i)) → Walk E Y x y n := by
  induction w with
  | start mem => exact ⟨fun _ => x,rfl,rfl,fun _ => mem,fun _ h => .start (h 0 (by omega))⟩
  | @step y z n w e uz ih =>
    obtain ⟨f,first,_,inside,travel⟩ := ih
    refine ⟨fun i => if i ≤ n then f i else z,by simp [first],by simp [show ¬ n+1 ≤ n by omega],?_,?_⟩
    · intro i; dsimp; split
      · exact inside i
      · exact uz
    · intro Y covered
      apply Walk.step (travel Y ?_) e
      · simpa [show ¬ n+1 ≤ n by omega] using covered (n+1) (by omega)
      intro i le
      simpa [le] using covered i (by omega)

theorem pathChoice {L : Nat} (U : α → Region V) (diam : Diameter E L)
    (ne : ∀ i, ∃ x, U i x)
    (conn : ∀ i x y, U i x → U i y → ∃ k, Walk E (U i) x y k)
    (sub : ∀ i j, R i j → Inc (U j) (U i))
    (sep : ∀ i j, Sep i j → ∀ x y, U i x → U j y → ¬ Touch E y x) :
    Nonempty (Paths R Sep E (Fin (L+1))) := by
  let B := Fin (L+1)
  let v := fun i => Classical.choose (ne i)
  have mem (i) : U i (v i) := Classical.choose_spec (ne i)
  have make (i j : α) : ∃ f : B → V, (∀ b, U i (f b)) ∧ (R i j →
      (∃ b, f b = v i) ∧ (∃ b, f b = v j) ∧
      ∀ Y : Region V, (∀ b, Y (f b)) → ∃ k, Walk E Y (v i) (v j) k) := by
    by_cases h : R i j
    · obtain ⟨t,w⟩ := conn i _ _ (mem i) (sub i j h _ (mem j))
      obtain ⟨k,le,path⟩ := diam _ _ _ t w
      obtain ⟨f,first,last,inside,go⟩ := trace path
      exact ⟨fun b => f b.val,fun _ => inside _,fun _ =>
        ⟨⟨⟨0,by omega⟩,first⟩,⟨⟨k,by omega⟩,last⟩,fun Y hit =>
          ⟨k,go Y (fun i hi => hit ⟨i,by omega⟩)⟩⟩⟩
    exact ⟨fun _ => v i,fun _ => mem i,fun e => False.elim (h e)⟩
  let p := fun i j => Classical.choose (make i j)
  have spec := fun i j => Classical.choose_spec (make i j)
  exact ⟨⟨v,p,fun i j h => ((spec i j).2 h).1,fun i j h => ((spec i j).2 h).2.1,
     fun i j h => ((spec i j).2 h).2.2,
     fun i j k l s _ _ b c => sep i k s _ _ ((spec i j).1 c) ((spec k l).1 b)⟩⟩

/-- Uniform height bound from induced diameter and exclusion of a
bipartite half-graph, with no path choices in the hypotheses. -/
theorem hierarchy (L m : Nat) :
    ∃ n, ∀ (α V : Type) (R Sep : α → α → Prop) (E : V → V → Prop)
      (U : α → Region V), Order R Sep → (∀ i j k, R i j → R j k → R i k) →
      Diameter E L → ¬ Half E m →
      (∀ i, ∃ x, U i x) →
      (∀ i x y, U i x → U i y → ∃ k, Walk E (U i) x y k) →
      (∀ i j, R i j → Inc (U j) (U i)) →
      (∀ i j, Sep i j → ∀ x y, U i x → U j y → ¬ Touch E y x) →
      ∀ X, ¬ Tree R Sep n X := by
  classical
  let B := Fin (L+1)
  let bs := List.finRange (L+1)
  let bits := bs.flatMap (fun x => bs.map (fun y => (x,y)))
  have full (x : B × B) : x ∈ bits :=
    List.mem_flatMap.mpr ⟨x.1,List.mem_finRange _,List.mem_map.mpr ⟨x.2,List.mem_finRange _,rfl⟩⟩
  obtain ⟨n,no⟩ := bounded bits full L m
  refine ⟨n,?_⟩
  intro α V R Sep E U ord trans diam noHalf ne conn sub sep
  obtain ⟨p⟩ := pathChoice U diam ne conn sub sep
  exact no α V R Sep E ord trans diam noHalf p
end LinearMatroid.PackingComb
