import LinearMatroid.CountCover

/-! A single designated bit forces full helper rank before comparisons. -/
namespace LinearMatroid.OneBitRank
open CountRepair CountCover SwapComponents
variable {α : Type} {M : Rank α} {x : α}

def free (M : Rank α) (x : α) (A : Mask α) := M.r A < M.r (add x A)

def pivot (M : Rank α) (x y : α) (A : Mask α) :=
  free M x A ∧ ¬free M x (add y A)

theorem off {A : Mask α} (h : free M x A) : ¬ A x := by
  intro e
  unfold free at h
  rw [show add x A = A by funext z; unfold add; grind] at h
  exact Nat.lt_irrefl _ h

theorem flipPivot {A : Mask α} {y : α} (h : pivot M x y A) : pivot M y x A := by
  have a := M.step y A
  have b := M.step y (add x A)
  rw [show add y (add x A) = add x (add y A) by funext z; unfold add; grind] at b
  unfold pivot free at *
  rw [show add y (add x A) = add x (add y A) by funext z; unfold add; grind]
  omega

/-- Some insertion flips the bit. -/
private theorem first (xs : List α) (A T : Mask α) (yes : free M x A)
    (no : ¬free M x (fun i => A i ∨ seen T xs i)) :
    ∃ y B, T y ∧ Sub A B ∧ (∀ i, B i → A i ∨ seen T xs i) ∧ pivot M x y B := by
  induction xs with
  | nil => simp [seen,yes] at no
  | cons z zs ih =>
    let C : Mask α := fun i => A i ∨ seen T zs i
    by_cases h : free M x C
    · by_cases t : T z
      · refine ⟨z,C,t,fun _ a => Or.inl a,?_,h,?_⟩
        · unfold C seen; simp only [List.mem_cons]; grind
        · rw [show add z C = (fun i => A i ∨ seen T (z::zs) i) by
            funext i; unfold add C seen; simp only [List.mem_cons]; grind]
          exact no
      · rw [show (fun i => A i ∨ seen T (z::zs) i) = C by
          funext i; unfold C seen; simp only [List.mem_cons]; grind] at no
        exact False.elim (no h)
    obtain ⟨y,B,t,s,b,p⟩ := ih h
    exact ⟨y,B,t,s,fun i hi => by
      specialize b i hi; unfold seen at *; simp only [List.mem_cons]; grind,p⟩

/-- Extend S by a subset of T until x is spanned, preserving all coloops of S. -/
private theorem extend (xs : List α) (S T : Mask α)
    (no : ¬free M x (fun i => S i ∨ seen T xs i)) :
    ∃ D, Sub D T ∧ ¬free M x (fun i => S i ∨ D i) ∧
      ∀ y, S y → free M y (erase S y) → free M y (fun i => erase S y i ∨ D i) := by
  induction xs generalizing S with
  | nil =>
    refine ⟨fun _ => False,fun _ h => h.elim,?_,?_⟩
    · simpa [seen] using no
    · simp
  | cons z zs ih =>
    by_cases h : T z ∧ free M z S
    · rw [show (fun i => S i ∨ seen T (z::zs) i) =
          (fun i => add z S i ∨ seen T zs i) by
          funext i; unfold add seen; simp only [List.mem_cons]; grind] at no
      obtain ⟨D,d,n,k⟩ := ih (add z S) no
      refine ⟨add z D,fun i a => a.elim (fun e => e.symm ▸ h.1) (d i),?_,?_⟩
      · rwa [show (fun i => S i ∨ add z D i) = (fun i => add z S i ∨ D i) by
          funext i; unfold add; grind]
      intro y hy f
      have ne : y ≠ z := fun e => off h.2 (e ▸ hy)
      have eq : erase (add z S) y = add z (erase S y) := by
        funext i; unfold erase add; grind
      rw [show (fun i => erase S y i ∨ add z D i) =
          (fun i => erase (add z S) y i ∨ D i) by rw [eq]; funext i; unfold add; grind]
      apply k y (Or.inr hy)
      rw [eq,free,show add y (add z (erase S y)) = add z S by
        funext i; unfold add erase; grind]
      have a := M.step z (erase S y)
      unfold free at f
      rw [show add y (erase S y) = S by funext i; unfold add erase; grind] at f
      have := h.2
      unfold free at this
      omega
    apply ih S
    intro f
    apply no
    by_cases t : T z
    · rw [show (fun i => S i ∨ seen T (z::zs) i) =
          add z (fun i => S i ∨ seen T zs i) by
          funext i; unfold add seen; simp only [List.mem_cons]; grind]
      exact Classical.byContradiction fun n =>
        h ⟨t,Rank.smaller (fun _ a => Or.inl a) (flipPivot (M := M) (x := x)
          (y := z) ⟨f,n⟩).1⟩
    rwa [show (fun i => S i ∨ seen T (z::zs) i) = (fun i => S i ∨ seen T zs i) by
      funext i; unfold seen; simp only [List.mem_cons]; grind]

/-- If S has any influence on x, some y in S can still influence x
after all of S except y have arrived. Assume S independent. -/
theorem lastPivot (xs : List α) (full : ∀ a, a ∈ xs) (S : Mask α)
    (ind : ∀ y, S y → free M y (erase S y))
    {z : α} (mem : S z) {T : Mask α} (p : pivot M x z T) :
    ∃ y B, S y ∧ Sub (erase S y) B ∧ pivot M x y B := by
  have n : ¬free M x (fun i => S i ∨ seen T xs i) := fun f =>
    p.2 (Rank.smaller (fun i a => a.elim (fun e => Or.inl (e.symm ▸ mem))
      (fun b => Or.inr ⟨full i,b⟩)) f)
  obtain ⟨D,d,no,k⟩ := extend xs S T n
  have yes : free M x D := Rank.smaller d p.1
  rw [show (fun i => S i ∨ D i) = (fun i => D i ∨ seen S xs i) by
    funext i; simp [seen,full,or_comm]] at no
  obtain ⟨y,B,sy,_,b,q⟩ := first xs D S yes no
  let C : Mask α := fun i => erase S y i ∨ D i
  have f : free M y C := k y sy (ind y sy)
  have sub : Sub B C := by
    have offy := off (flipPivot q).1
    intro i hi
    specialize b i hi
    unfold C erase seen at *
    grind
  have r := flipPivot (M := M) (x := y) (y := x) (A := C)
    ⟨f,fun l => (flipPivot q).2 (Rank.smaller (fun i a => Or.imp id (sub i) a) l)⟩
  exact ⟨y,C,sy,fun _ a => Or.inl a,r⟩

private theorem strictCount (xs : List α) (A B : Mask α) (s : Sub A B)
    (i : α) (m : i ∈ xs) (b : B i) (a : ¬ A i) :
    sizeOfMask A xs < sizeOfMask B xs := by
  have mono (ys : List α) : sizeOfMask A ys ≤ sizeOfMask B ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have := s x
      simp only [sizeOfMask,tally] at *
      split <;> split <;> grind
  induction xs with
  | nil => contradiction
  | cons x t ih =>
    have := mono t
    have := s x
    rcases List.mem_cons.mp m with e|m
    · subst x
      simp only [sizeOfMask,tally] at *
      simp [a,b]; omega
    · specialize ih m
      simp only [sizeOfMask,tally] at *
      split <;> split <;> grind


/-- An unordered helper must distinguish swaps flipping a requested bit. -/
def detects (M : Rank α) (g : Poly α) (X : Mask α) :=
  ∀ x y A, X x → x ≠ y → pivot M x y A → inc g x A ≠ inc g x (add y A)

theorem positive {g : Poly α} {X : Mask α} (ok : detects M g X)
    {y : α} {A : Mask α} (hx : X x) (ne : x ≠ y) (p : pivot M x y A) :
    0 < inc g x A ∧ 0 < inc g y A := by
  have lt := Nat.lt_of_le_of_ne (CountCover.dr g x (A := A) (B := add y A)
    (fun _ h => Or.inr h) (fun h => h.elim ne (off p.1))) (Ne.symm (ok x y A hx ne p))
  have a := g.mono (add x A) (add x (add y A)) (fun i h => Or.imp id Or.inr h)
  unfold inc at *
  omega

/-- Pointwise domination on every set of labels incident to requested swaps. -/
theorem dominates (xs : List α) (full : ∀ a, a ∈ xs)
    {g : Poly α} {X : Mask α} (ok : detects M g X) (S : Mask α)
    (touch : ∀ z, S z → ∃ x y T, X x ∧ x ≠ y ∧ pivot M x y T ∧ (z = x ∨ z = y)) :
    M.r S ≤ g.f S := by
  suffices ∀ n, sizeOfMask S xs = n → M.r S ≤ g.f S from this _ rfl
  intro n
  induction n using Nat.strongRecOn generalizing S with
  | ind n ih =>
    intro eq
    by_cases bad : g.f S < M.r S
    · have flat (y : α) (hy : S y) : free M y (erase S y) ∧ inc g y (erase S y) = 0 := by
        have u := strictCount xs (erase S y) S (fun _ h => h.1) y (full y) hy
          (fun h => h.2 rfl)
        rw [eq] at u
        have t := ih _ u _ (fun i h => touch i h.1) rfl
        have a := g.mono (erase S y) S (fun _ h => h.1)
        have b := M.step y (erase S y)
        unfold free inc
        rw [show add y (erase S y) = S by funext i; unfold add erase; grind] at b ⊢
        omega
      have ex : ∃ z, S z := by
        apply Classical.byContradiction
        intro h
        rw [show S = fun _ => False by funext i; grind, M.zero] at bad
        omega
      obtain ⟨z,hz⟩ := ex
      obtain ⟨a,b,T,ha,ne,p,e⟩ := touch z hz
      by_cases h : S a
      · let U : Mask α := fun i => i ≠ a
        have s : Sub (add b T) U := by
          intro i hi; intro eq; subst i; exact hi.elim ne (off p.1)
        have no : ¬free M a U := fun f => p.2 (Rank.smaller s f)
        have c := flat a h
        -- Use the first flip between S-a and the latest possible context.
        have q : ¬free M a (fun i => erase S a i ∨ seen U xs i) :=
          fun f => no (Rank.smaller (fun i v => Or.inr ⟨full i,v⟩) f)
        obtain ⟨y,B,hy,sub,_,r⟩ := first xs _ U c.1 q
        have := (positive ok ha (Ne.symm hy) r).1
        have := CountCover.dr g a sub (off r.1)
        omega
      have hb : S b := by grind
      obtain ⟨y,B,hy,sub,r⟩ := lastPivot xs full S (fun i u => (flat i u).1) hb p
      have := (positive ok ha (fun f => h (f.symm ▸ hy)) r).2
      have := CountCover.dr g y sub (off (flipPivot r).1)
      have := (flat y hy).2
      omega
    omega

/-- A hitting test using the earliest of the marked competitors. -/
def hits (C A : Mask α) := ∃ y, C y ∧ A y

/-- An integer helper of rank at most one can only test whether
the prefix hits a fixed set, provided x itself has positive marginal
at the empty set. -/
theorem unitTest (xs : List α) (full : ∀ a, a ∈ xs)
    (g : Poly α) (unit : g.f allItems ≤ 1)
    (x : α) (pos : 0 < g.f (add x (fun _ => False))) (A : Mask α) :
    inc g x A = 0 ↔ hits (fun y => 0 < g.f (add y (fun _ => False))) A := by
  have bound (B : Mask α) : g.f B ≤ 1 :=
    Nat.le_trans (g.mono B allItems (fun _ _ => trivial)) unit
  have low := g.mono _ (add x A) (fun i (h : add x (fun _ => False) i) =>
    Or.inl (h.resolve_right id))
  unfold inc hits
  constructor
  · intro eq
    apply Classical.byContradiction
    intro miss
    have z (ys : List α) : g.f (seen A ys) = 0 := by
      induction ys with
      | nil => rw [show seen A [] = fun _ => False by funext i; simp [seen], g.zero]
      | cons y ys ih =>
        by_cases h : A y
        · have e : ¬ 0 < g.f (add y (fun _ => False)) := fun l => miss ⟨y,l,h⟩
          have q := g.sub (add y (fun _ => False)) (seen A ys)
          rw [show (fun i => add y (fun _ => False) i ∨ seen A ys i) = seen A (y::ys) by
            funext i; simp only [add,seen,List.mem_cons]; grind] at q
          omega
        rwa [show seen A (y::ys) = seen A ys by
          funext i; simp only [seen,List.mem_cons]; grind]
    have a := z xs
    rw [show seen A xs = A by funext i; simp [seen,full]] at a
    omega
  · rintro ⟨y,h,m⟩
    have := g.mono (add y (fun _ => False)) A (fun i e => by unfold add at e; grind)
    have := bound (add x A)
    omega

/-- All simultaneously essential competitors contribute at least one unit each. -/
theorem essential (g : Poly α) (A : Mask α) (ys : List α) (nd : ys.Nodup)
    (mem : ∀ y ∈ ys, A y) (pos : ∀ y ∈ ys, 0 < inc g y (erase A y)) :
    ys.length ≤ g.f A := by
  induction ys generalizing A with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨offy,tail⟩ := List.nodup_cons.mp nd
    have my := mem y (by simp)
    have py := pos y (by simp)
    have h := ih (erase A y) tail (fun z hz =>
      ⟨mem z (by simp [hz]), fun e => offy (e ▸ hz)⟩) (fun z hz =>
      Nat.lt_of_lt_of_le (pos z (by simp [hz]))
        (CountCover.dr g z (fun _ a => ⟨a.1.1,a.2⟩) (fun a => a.2 rfl)))
    unfold inc at py
    rw [show add y (erase A y) = A by funext i; unfold add erase; grind] at py
    simp only [List.length_cons]
    omega

/-- On the competitors alone, mark the generators whose principal
ideal loses. One extra test on the unmarked ideal is exact. -/
theorem principalTest (P : α → α → Prop)
    (trans : ∀ a b c, P a b → P b c → P a c)
    (lose : Mask α → Prop) (mono : ∀ A B, Sub A B → lose A → lose B) :
    let down := fun y i => i = y ∨ P i y
    let marked := fun y => lose (down y)
    (∃ C, ∀ A, ideal P A → (lose A ↔ hits C A)) ↔ ¬lose (fun y => ¬ marked y) := by
  intro down marked
  constructor
  · rintro ⟨C,test⟩ bad
    have closed : ideal P (fun y => ¬marked y) := by
      intro a b p n m
      apply n
      apply mono (down a) (down b) _ m
      intro i h
      exact Or.inr (h.elim (fun e => e.symm ▸ p) (fun q => trans i a b q p))
    obtain ⟨y,cy,ny⟩ := (test _ closed).mp bad
    apply ny
    apply (test (down y) ?_).mpr ⟨y,cy,Or.inl rfl⟩
    intro a b p h
    exact Or.inr (h.elim (fun e => e ▸ p) (fun q => trans a b y p q))
  · intro clear
    refine ⟨marked,fun A h => ⟨?_,?_⟩⟩
    · intro l
      apply Classical.byContradiction
      intro miss
      exact clear (mono A _ (fun y a m => miss ⟨y,m,a⟩) l)
    · rintro ⟨y,m,a⟩
      exact mono (down y) A (fun i t => t.elim (fun e => e.symm ▸ a)
        (fun p => h i y p a)) m

end LinearMatroid.OneBitRank
