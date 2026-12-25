import LinearMatroid.AnchorRounds

/-! Independent advances between arbitrary extensions. -/
namespace LinearMatroid.BatchDistance
open ChainRange RangeUnion AnchorRounds Classical
noncomputable section
variable {α : Type} {p : Rel α} {a b c : α → Nat} {k n : Nat}

inductive Chain (p : Rel α) (U : Mask α) : Nat → α → Prop
  | one {x} : U x → Chain p U 1 x
  | next {i x y} : Chain p U i x → p x y → U y → Chain p U (i+1) y

def short (p : Rel α) (k : Nat) (U : Mask α) :=
  ∀ x, ¬Chain p U (k+1) x

theorem shrink {U V : Mask α} (h : short p k V) (s : ∀ x, U x → V x) :
    short p k U := by
  have aux {i x} (r : Chain p U i x) : Chain p V i x := by
    induction r with
    | one u => exact .one (s _ u)
    | next _ xy u ih => exact .next ih xy (s _ u)
  exact fun x r => h x (aux r)

def diff (a b : α → Nat) (i j : Nat) : Mask α := fun x => a x < i ∧ j ≤ b x
def safe (p : Rel α) (k : Nat) (a b : α → Nat) (i j : Nat) :=
  short p k (diff a b i j) ∧ short p k (diff b a j i)

structure Input (p : Rel α) (n : Nat) (a : α → Nat) : Prop where
  ord : ordered p a
  inj : ∀ x y, a x = a y → x = y
  lim : ∀ x, a x < n

/-- No two mutually incomparable chains with k+1 members each. -/
def widthBound (p : Rel α) (k : Nat) :=
  ∀ U V : Mask α, (∀ x y, U x → V y → x ≠ y ∧ ¬p x y ∧ ¬p y x) →
    short p k U ∨ short p k V

theorem advance (A : Input p n a) (B : Input p n b) (w : widthBound p k)
    {i j : Nat} (ok : safe p k a b i j) :
    safe p k a b (i+1) j ∨ safe p k a b i (j+1) ∨ safe p k a b (i+1) (j+1) := by
  by_cases same : ∃ x, a x = i ∧ b x = j
  · obtain ⟨x,h,g⟩ := same
    right; right
    constructor
    · apply shrink ok.1
      intro y; have := A.inj y x; unfold diff; grind
    · apply shrink ok.2
      intro y; have := B.inj y x; unfold diff; grind
  have cross : ∀ x y, diff a b (i+1) j x → diff b a (j+1) i y →
      x ≠ y ∧ ¬p x y ∧ ¬p y x := by
    intro x y u v
    unfold diff at *
    have := A.ord y x
    have := B.ord x y
    grind
  rcases w _ _ cross with l | r
  · exact .inl ⟨l,shrink ok.2 (by unfold diff; intros; omega)⟩
  · exact .inr (.inl ⟨shrink ok.1 (by unfold diff; intros; omega),r⟩)

structure Clock (a : α → Nat) (i : Nat) (f : α → Nat) : Prop where
  zero : ∀ x, f x = 0 ↔ a x < i
  inc : ∀ x y, i ≤ a x → a x < a y → f x < f y

def tick (a : α → Nat) (i : Nat) (f : α → Nat) (x : α) :=
  if a x < i then 0 else f x + 1

theorem rewind {i u : Nat} {f : α → Nat} (_d : i ≤ u) (e : u ≤ i+1)
    (h : Clock a u f) : Clock a i (tick a i f) := by
  constructor
  · intro x; unfold tick; split <;> simp_all
  · intro x y l r
    have := h.zero x
    have := h.zero y
    have := h.inc x y
    unfold tick; grind

theorem align (A : Input p n a) (B : Input p n b) (w : widthBound p k)
    (fuel i j : Nat) (budget : n-i + (n-j) ≤ fuel) (ok : safe p k a b i j) :
    ∃ f g, Clock a i f ∧ Clock b j g ∧ ∀ t, safe p k f g (t+1) (t+1) := by
  induction fuel generalizing i j with
  | zero =>
    have full (x : α) := And.intro (A.lim x) (B.lim x)
    refine ⟨fun _ => 0,fun _ => 0,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
    · intro x; have := full x; omega
    · intro x y; have := full x; omega
    · intro x; have := full x; omega
    · intro x y; have := full x; omega
    · intro t
      exact ⟨shrink ok.1 (by unfold diff; intros; omega),
        shrink ok.2 (by unfold diff; intros; omega)⟩
  | succ m ih =>
    by_cases done : n ≤ i ∧ n ≤ j
    · have full (x : α) := And.intro (A.lim x) (B.lim x)
      refine ⟨fun _ => 0,fun _ => 0,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
      · intro x; have := full x; omega
      · intro x y; have := full x; omega
      · intro x; have := full x; omega
      · intro x y; have := full x; omega
      · intro t
        exact ⟨shrink ok.1 (by unfold diff; intros; omega),
          shrink ok.2 (by unfold diff; intros; omega)⟩
    have step : ∃ u v, i ≤ u ∧ u ≤ i+1 ∧ j ≤ v ∧ v ≤ j+1 ∧
        n-u + (n-v) ≤ m ∧ safe p k a b u v := by
      by_cases hi : n ≤ i
      · refine ⟨i,j+1,by omega,by omega,by omega,by omega,by omega,
          shrink ok.1 (by unfold diff; intros; omega),shrink ok.2 ?_⟩
        intro x; have := A.lim x; unfold diff; omega
      by_cases hj : n ≤ j
      · refine ⟨i+1,j,by omega,by omega,by omega,by omega,by omega,
          shrink ok.1 ?_,shrink ok.2 (by unfold diff; intros; omega)⟩
        intro x; have := B.lim x; unfold diff; omega
      rcases advance A B w ok with h|h|h
      · exact ⟨i+1,j,by omega,by omega,by omega,by omega,by omega,h⟩
      · exact ⟨i,j+1,by omega,by omega,by omega,by omega,by omega,h⟩
      · exact ⟨i+1,j+1,by omega,by omega,by omega,by omega,by omega,h⟩
    obtain ⟨u,v,d,e,r,s,z,h⟩ := step
    obtain ⟨f,g,F,G,H⟩ := ih u v z h
    refine ⟨_,_,rewind d e F,rewind r s G,?_⟩
    intro t
    cases t with
    | zero =>
      constructor
      · apply shrink ok.1; intro x; unfold diff tick; grind
      · apply shrink ok.2; intro x; unfold diff tick; grind
    | succ t =>
      constructor
      · apply shrink (H t).1; intro x; have := F.zero x; unfold diff tick; grind
      · apply shrink (H t).2; intro x; have := G.zero x; unfold diff tick; grind

def push (p : Rel α) (c f : α → Nat) (y : α) : List α → Nat
  | [] => c y
  | x::xs => if p x y then max (f x) (push p c f y xs) else push p c f y xs

theorem spec (p : Rel α) (c f : α → Nat) (y : α) (xs : List α) :
    c y ≤ push p c f y xs ∧
    (∀ x, x ∈ xs → p x y → f x ≤ push p c f y xs) ∧
    (push p c f y xs = c y ∨ ∃ x, p x y ∧ push p c f y xs = f x) := by
  induction xs with
  | nil => simp [push]
  | cons z zs ih =>
    simp only [push,List.mem_cons]
    split <;> grind

def run (p : Rel α) (xs : List α) (a c : α → Nat) : Nat → α → Nat
  | 0 => a
  | i+1 => fun y => push p c (run p xs a c i) y xs

variable {xs : List α}

theorem down (full : ∀ x, x ∈ xs) (oa : ordered p a) (le : ∀ x, c x ≤ a x)
    (i : Nat) (y : α) : c y ≤ run p xs a c (i+1) y ∧
    run p xs a c (i+1) y ≤ run p xs a c i y := by
  induction i generalizing y with
  | zero =>
    simp only [run]
    obtain ⟨h,_,r⟩ := spec p c a y xs
    refine ⟨h,?_⟩
    rcases r with e|⟨x,r,e⟩
    · exact e ▸ le y
    · rw [e]; exact Nat.le_of_lt (oa x y r)
  | succ i ih =>
    rw [run]; dsimp only
    obtain ⟨h,_,r⟩ := spec p c (run p xs a c (i+1)) y xs
    refine ⟨h,?_⟩
    rcases r with e|⟨x,r,e⟩
    · rw [e]; exact (ih y).1
    · rw [e]
      exact Nat.le_trans (ih x).2 ((spec p c (run p xs a c i) y xs).2.1 x (full x) r)

theorem witness (full : ∀ x, x ∈ xs) (oa : ordered p a) (oc : ordered p c) (le : ∀ x, c x ≤ a x)
    (i t : Nat) (y : α) (l : c y ≤ t) (h : t < run p xs a c i y) :
    Chain p (fun x => c x ≤ t ∧ t < a x) (i+1) y := by
  induction i generalizing y with
  | zero => exact .one ⟨l,h⟩
  | succ i ih =>
    have upper (j : Nat) : run p xs a c j y ≤ a y := by
      induction j with
      | zero => exact Nat.le_refl _
      | succ j hj => exact Nat.le_trans (down full oa le j y).2 hj
    have u := upper (i+1)
    rw [run] at h; dsimp only at h
    rcases (spec p c (run p xs a c i) y xs).2.2 with e|⟨x,r,e⟩
    · omega
    · have := oc x y r
      exact .next (ih x (by omega) (by omega)) r ⟨l,Nat.lt_of_lt_of_le (by rw [run]; exact h) u⟩

def key (n : Nat) (d f : α → Nat) (x : α) := f x * n + d x

theorem lex {i j x y : Nat} (l : i < j) (h : x < n) : i*n+x < j*n+y := by
  have := Nat.mul_le_mul_right n l
  rw [Nat.succ_mul] at this
  omega

def Path (p : Rel α) (k : Nat) (a c : α → Nat) :=
  ∃ f : Nat → α → Nat, earlier (f 0) = earlier a ∧ f k = c ∧
    ∀ i, i < k → (∀ x, f (i+1) x ≤ f i x) ∧ distinct (f i) (f (i+1)) ∧
      ∀ S, Ext p (earlier (mix (f i) (f (i+1)) S))

theorem prefixPath {k : Nat} {d g : α → Nat} (full : ∀ x, x ∈ xs) (D : Input p n d)
    (A : Input p n a) (G : Clock a 0 g) (_oc : ordered p c) (le : ∀ x, c x ≤ g x) :
    Path p k a (key n d (run p xs g c k)) := by
  have og : ordered p g := fun x y r => G.inc x y (Nat.zero_le _) (A.ord x y r)
  let f := run p xs g c
  have dec (i x) : f (i+1) x ≤ f i x := (down full og le i x).2
  refine ⟨fun i => key n d (f i),?_,?_,?_⟩
  · funext x y
    apply propext
    change g x*n+d x < g y*n+d y ↔ a x < a y
    constructor
    · intro h
      have r := A.inj x y
      have s : a y < a x → g y*n+d y < g x*n+d x :=
        fun u => lex (G.inc y x (Nat.zero_le _) u) (D.lim y)
      grind
    · exact fun u => lex (G.inc x y (Nat.zero_le _) u) (D.lim x)
  · rfl
  · intro i _
    have sep : distinct (key n d (f i)) (key n d (f (i+1))) := by
      have aux (x y : α) (ne : x ≠ y) (u v : Nat) : u*n+d x ≠ v*n+d y := by
        have l : u < v → u*n+d x < v*n+d y := fun r => lex r (D.lim x)
        have r : v < u → v*n+d y < u*n+d x := fun r => lex r (D.lim y)
        have := D.inj x y
        grind
      intro x y ne u v h j
      unfold key at *
      rcases h with rfl|rfl <;> rcases j with rfl|rfl <;> exact aux x y ne _ _
    have mono (x) : key n d (f (i+1)) x ≤ key n d (f i) x :=
      Nat.add_le_add_right (Nat.mul_le_mul_right n (dec i x)) _
    refine ⟨mono,sep,fun S => legal sep S ?_⟩
    intro x y r
    have h : f i x ≤ f (i+1) y := (spec p c (f i) y xs).2.1 x (full x) r
    have lt : key n d (f i) x < key n d (f (i+1)) y := by
      unfold key
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right n h) (D.ord x y r)
    have := mono x
    have := mono y
    unfold mix; grind

theorem path {d g : α → Nat} (full : ∀ x, x ∈ xs) (D : Input p n d)
    (A : Input p n a) (G : Clock a 0 g) (oc : ordered p c) (le : ∀ x, c x ≤ g x)
    (small : ∀ t, short p k (fun x => c x ≤ t ∧ t < g x)) :
    Path p k a (key n d c) := by
  have og : ordered p g := fun x y r => G.inc x y (Nat.zero_le _) (A.ord x y r)
  let f := run p xs g c
  have eq : f k = c := by
    funext x
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun h => small (c x) x (witness full og oc le k _ x (Nat.le_refl _) h))
    · cases k with
      | zero => exact le x
      | succ i => exact (down full og le i x).1
  have result : Path p k a (key n d (f k)) := prefixPath full D A G oc le
  rwa [eq] at result

theorem distance (full : ∀ x, x ∈ xs) (A : Input p n a) (B : Input p n b)
    (w : widthBound p k) : ∃ c, Path p k a c ∧ Path p k b c := by
  have empty (U : Mask α) (e : ∀ x, ¬U x) : short p k U := by
    intro x h
    cases h with
    | one u => exact e _ u
    | next _ _ u => exact e _ u
  obtain ⟨f,g,F,G,H⟩ := align A B w (n+n) 0 0 (by omega)
    ⟨empty _ (by unfold diff; intros; omega),empty _ (by unfold diff; intros; omega)⟩
  have of' : ordered p f := fun x y r => F.inc x y (Nat.zero_le _) (A.ord x y r)
  have og : ordered p g := fun x y r => G.inc x y (Nat.zero_le _) (B.ord x y r)
  have oc := common of' og
  refine ⟨_,path full A A F oc (fun _ => Nat.min_le_left _ _) ?_,
    path full A B G oc (fun _ => Nat.min_le_right _ _) ?_⟩
  · intro t; apply shrink (H t).2; intro x; unfold meet diff; omega
  · intro t; apply shrink (H t).1; intro x; unfold meet diff; omega

end
end LinearMatroid.BatchDistance
