import Std

/-! Finite Ramsey thinning on chains of a binary hierarchy.
The relation R is strict descent. Sep records incomparable branches.
No level preservation is required. -/
namespace LinearMatroid.ChainThinning
variable {α : Type}
abbrev Region (α : Type) := α → Prop
def Inc (X Y : Region α) := ∀ i, X i → Y i

variable (R Sep : α → α → Prop)
def Fork (a : α) (A B : Region α) : Region α := fun i => i = a ∨ A i ∨ B i

inductive Tree : Nat → Region α → Prop
  | leaf : Tree 0 (fun _ => False)
  | node {a : α} {n : Nat} {A B : Region α}
    (l : Tree n A) (r : Tree n B)
    (below : ∀ i, A i ∨ B i → R a i)
    (apart : ∀ i j, A i → B j → Sep i j) :
    Tree (n+1) (Fork a A B)

structure Order : Prop where
  asym : ∀ i j, R i j → ¬ R j i
  sep : ∀ i j, Sep i j → ¬ R i j ∧ ¬ R j i

def Chain (X : Region α) (xs : List α) :=
  (∀ i ∈ xs, X i) ∧ xs.Pairwise R

def Solid (f : List α → Bool) (k : Nat) (X : Region α) (b : Bool) :=
  ∀ xs, xs.length = k → Chain R X xs → f xs = b

variable {R Sep}

theorem truncate {n m : Nat} {X : Region α} (t : Tree R Sep n X) (le : m ≤ n) :
    ∃ Y, Inc Y X ∧ Tree R Sep m Y := by
  induction t with
  | leaf =>
    have : m = 0 := by omega
    subst m
    exact ⟨_,fun _ h => h,.leaf⟩
  | @node a j A B l r below apart ih _ =>
    by_cases eq : m = j+1
    · subst m
      exact ⟨_,fun _ h => h,.node l r below apart⟩
    obtain ⟨Y,s,t⟩ := ih (by omega)
    exact ⟨Y,fun i h => .inr (.inl (s i h)),t⟩

private theorem side {A B : Region α} (ord : Order R Sep)
    (apart : ∀ i j, A i → B j → Sep i j)
    {xs : List α} (mem : ∀ i ∈ xs, A i ∨ B i) (ch : xs.Pairwise R) :
    Chain R A xs ∨ Chain R B xs := by
  cases xs with
  | nil => exact .inl ⟨by simp,ch⟩
  | cons x xs =>
    have front := (List.pairwise_cons.mp ch).1
    rcases mem x (by simp) with ax|bx
    · refine .inl ⟨?_,ch⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|m
      · exact ax
      exact (mem i hi).resolve_right (fun b => (ord.sep _ _ (apart x i ax b)).1 (front i m))
    · refine .inr ⟨?_,ch⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|m
      · exact bx
      exact (mem i hi).resolve_left (fun a => (ord.sep _ _ (apart i x a bx)).2 (front i m))

private theorem join {A B : Region α} {a : α} (ord : Order R Sep)
    (below : ∀ i, A i ∨ B i → R a i)
    (apart : ∀ i j, A i → B j → Sep i j)
    {f : List α → Bool} {k : Nat} {b : Bool}
    (rest : Solid R (fun xs => f (a::xs)) k (fun i => A i ∨ B i) b)
    (ha : Solid R f (k+1) A b) (hb : Solid R f (k+1) B b) :
    Solid R f (k+1) (Fork a A B) b := by
  intro xs len chain
  obtain ⟨mem,ch⟩ := chain
  cases xs with
  | nil => simp at len
  | cons x xs =>
    obtain ⟨front,tail⟩ := List.pairwise_cons.mp ch
    have no (i : α) (m : i ∈ xs) : A i ∨ B i := by
      refine (mem i (by simp [m])).resolve_left ?_
      rintro rfl
      have e := front i m
      rcases mem x (by simp) with rfl|h
      · exact ord.asym _ _ e e
      exact ord.asym _ _ e (below x h)
    rcases mem x (by simp) with eq|h
    · subst x; exact rest xs (by simpa using len) ⟨no,tail⟩
    have all : ∀ i ∈ x::xs, A i ∨ B i := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl|m
      · exact h
      exact no i m
    exact (side ord apart all ch).elim (ha _ len) (hb _ len)

def Result (R Sep : α → α → Prop) (f : List α → Bool) (k r b : Nat) (X : Region α) :=
  (∃ Y, Inc Y X ∧ Tree R Sep r Y ∧ Solid R f k Y true) ∨
  (∃ Y, Inc Y X ∧ Tree R Sep b Y ∧ Solid R f k Y false)

def Enough (α : Type) (k r b n : Nat) :=
  ∀ (R Sep : α → α → Prop), Order R Sep → ∀ f X, Tree R Sep n X →
    Result R Sep f k r b X

private theorem step {k r b m n : Nat} (small : Enough α k (m+1) (m+1) n)
    (red : ∃ h ≤ m, Enough α (k+1) r (b+1) h)
    (blue : ∃ h ≤ m, Enough α (k+1) (r+1) b h) :
    Enough α (k+1) (r+1) (b+1) (n+1) := by
  intro R Sep ord f X tree
  cases tree with
  | @node a _ A B l _ below _ =>
    have done {Y} (s : Inc Y A) {v : Bool}
        (t : Tree R Sep (m+1) Y) (sol : Solid R (fun xs => f (a::xs)) k Y v) :
        Result R Sep f (k+1) (r+1) (b+1) (Fork a A B) := by
      cases t with
      | @node c _ C D left right _ apart =>
        have subC : Inc C A := fun i h => s i (.inr (.inl h))
        have subD : Inc D A := fun i h => s i (.inr (.inr h))
        have assemble {L T : Region α} {j : Nat}
            (sl : Inc L C) (st : Inc T D) (tl : Tree R Sep j L) (tt : Tree R Sep j T)
            (hl : Solid R f (k+1) L v) (ht : Solid R f (k+1) T v) :
            ∃ Z, Inc Z (Fork a A B) ∧ Tree R Sep (j+1) Z ∧ Solid R f (k+1) Z v := by
          have down (i) (hi : L i ∨ T i) : A i :=
            hi.elim (fun e => subC i (sl i e)) (fun e => subD i (st i e))
          have d (i) (hi : L i ∨ T i) := below i (.inl (down i hi))
          have cross (i j) (li : L i) (tj : T j) := apart i j (sl i li) (st j tj)
          refine ⟨_,fun i hi => Or.imp_right (fun h => .inl (down i h)) hi,
            .node tl tt d cross,join ord d cross ?_ hl ht⟩
          exact fun xs len ch => sol xs len ⟨fun i hi => .inr
            ((ch.1 i hi).imp (sl i) (st i)),ch.2⟩
        cases v with
        | true =>
          obtain ⟨h,le,ok⟩ := red
          obtain ⟨L,lc,tl⟩ := truncate left le
          obtain ⟨T,td,tt⟩ := truncate right le
          rcases ok _ _ ord f L tl with ⟨I,il,ti,si⟩|⟨I,il,ti,si⟩
          · rcases ok _ _ ord f T tt with ⟨J,jt,tj,sj⟩|⟨J,jt,tj,sj⟩
            · exact .inl (assemble (fun i x => lc i (il i x)) (fun j x => td j (jt j x)) ti tj si sj)
            · exact .inr ⟨J,fun j x => .inr (.inl (subD j (td j (jt j x)))),tj,sj⟩
          · exact .inr ⟨I,fun i x => .inr (.inl (subC i (lc i (il i x)))),ti,si⟩
        | false =>
          obtain ⟨h,le,ok⟩ := blue
          obtain ⟨L,lc,tl⟩ := truncate left le
          obtain ⟨T,td,tt⟩ := truncate right le
          rcases ok _ _ ord f L tl with ⟨I,il,ti,si⟩|⟨I,il,ti,si⟩
          · exact .inl ⟨I,fun i x => .inr (.inl (subC i (lc i (il i x)))),ti,si⟩
          rcases ok _ _ ord f T tt with ⟨J,jt,tj,sj⟩|⟨J,jt,tj,sj⟩
          · exact .inl ⟨J,fun j x => .inr (.inl (subD j (td j (jt j x)))),tj,sj⟩
          exact .inr (assemble (fun i x => lc i (il i x)) (fun j x => td j (jt j x)) ti tj si sj)
    rcases small _ _ ord (fun xs => f (a::xs)) A l with ⟨_,s,t,h⟩|⟨_,s,t,h⟩
    · exact done s t h
    · exact done s t h

theorem ramsey (k r b : Nat) : ∃ n, ∀ α : Type, Enough α k r b n := by
  induction k generalizing r b with
  | zero =>
    refine ⟨max r b,?_⟩
    intro α R Sep _ f X t
    cases h : f [] with
    | true =>
      obtain ⟨Y,s,u⟩ := truncate t (Nat.le_max_left r b)
      exact .inl ⟨Y,s,u,fun xs z _ => by rwa [List.eq_nil_of_length_eq_zero z]⟩
    | false =>
      obtain ⟨Y,s,u⟩ := truncate t (Nat.le_max_right r b)
      exact .inr ⟨Y,s,u,fun xs z _ => by rwa [List.eq_nil_of_length_eq_zero z]⟩
  | succ k ih =>
    induction r generalizing b with
    | zero =>
      exact ⟨0,fun _ _ _ _ _ _ _ => .inl ⟨_,fun _ h => False.elim h,.leaf,by
        intro xs len ch
        cases xs with
        | nil => simp at len
        | cons x xs => exact False.elim (ch.1 x (by simp))⟩⟩
    | succ r hr =>
      induction b with
      | zero =>
        exact ⟨0,fun _ _ _ _ _ _ _ => .inr ⟨_,fun _ h => False.elim h,.leaf,by
          intro xs len ch
          cases xs with
          | nil => simp at len
          | cons x xs => exact False.elim (ch.1 x (by simp))⟩⟩
      | succ b hb =>
        obtain ⟨a,aa⟩ := hr (b+1)
        obtain ⟨c,cc⟩ := hb
        obtain ⟨n,small⟩ := ih (max a c+1) (max a c+1)
        exact ⟨n+1,fun α => step (small α) ⟨a,Nat.le_max_left _ _,aa α⟩ ⟨c,Nat.le_max_right _ _,cc α⟩⟩

theorem many {β : Type} (bits : List β) (k h : Nat) :
    ∃ n, ∀ (α : Type) (R Sep : α → α → Prop), Order R Sep →
      ∀ (f : β → List α → Bool) X, Tree R Sep n X →
        ∃ Y, Inc Y X ∧ Tree R Sep h Y ∧ ∀ b ∈ bits, ∃ v, Solid R (f b) k Y v := by
  induction bits generalizing h with
  | nil => exact ⟨h,fun _ _ _ _ _ X t => ⟨X,fun _ a => a,t,by simp⟩⟩
  | cons a bits ih =>
    obtain ⟨m,ok⟩ := ramsey k h h
    obtain ⟨n,prev⟩ := ih m
    refine ⟨n,?_⟩
    intro α R Sep o f X t
    obtain ⟨Z,zx,tz,others⟩ := prev α R Sep o f X t
    have one : ∃ Y, Inc Y Z ∧ Tree R Sep h Y ∧ ∃ v, Solid R (f a) k Y v := by
      rcases ok α R Sep o (f a) Z tz with ⟨Y,s,u,g⟩|⟨Y,s,u,g⟩
      · exact ⟨Y,s,u,true,g⟩
      · exact ⟨Y,s,u,false,g⟩
    obtain ⟨Y,yz,ty,ha⟩ := one
    refine ⟨Y,fun i hi => zx i (yz i hi),ty,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with eq|m
    · subst b; exact ha
    obtain ⟨v,s⟩ := others b m
    exact ⟨v,fun xs len ch => s xs len ⟨fun i hi => yz i (ch.1 i hi),ch.2⟩⟩
end LinearMatroid.ChainThinning
