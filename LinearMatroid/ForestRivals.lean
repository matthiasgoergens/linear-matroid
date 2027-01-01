import LinearMatroid.ChainRivals

/-! Paths of nested tests may share paid nodes. Row heights can decrease
between visits, so a node may be reached by different paths. -/
namespace LinearMatroid.ForestRivals
open Classical LocalOrder Freeze LaminarScreen ChainRivals
noncomputable section
variable {α : Type}

structure Node (α : Type) where
  area : Mask α
  height : α → Nat

def after (a : Node α) (x : α) := a.height x + if a.area x then 0 else 1

def base (B : Mask α) (h : α → Nat) (k : Nat) : Mask α := fun x => B x ∧ k ≤ h x

/-- A path ending with available predecessors D and row heights f. -/
inductive Path (B : Mask α) (h : α → Nat) (nodes : List (Node α)) (y : α) :
    Mask α → (α → Nat) → Prop
  | start : Path B h nodes y allItems h
  | step {D f} (a : Node α) (prev : Path B h nodes y D f)
      (paid : a ∈ nodes) (target : a.area y) (sub : Sub a.area D)
      (low : ∀ x, B x → a.height x ≤ f x) : Path B h nodes y a.area (after a)

variable (M : Rank α) (B : Mask α) (h : α → Nat)
def hit (k : Nat) (a : Node α) (y : α) (t : List α) :=
  pick M (base B a.height k) a.area y t ∧ ¬pick M (base B (after a) k) a.area y t

theorem pivot {nodes : List (Node α)} {y : α} {D : Mask α} {f : α → Nat}
    {k : Nat} {t : List α} (path : Path B h nodes y D f)
    (win : pick M (base B h k) allItems y t)
    (lost : ¬pick M (base B f k) D y t) :
    ∃ a ∈ nodes, hit M B k a y t := by
  induction path with
  | start => exact False.elim (lost win)
  | @step D f a prev paid target sub low ih =>
    by_cases w : pick M (base B f k) D y t
    · refine ⟨a,paid,⟨target,Rank.smaller ?_ w.2⟩,lost⟩
      rintro x (⟨b,u⟩|⟨v,u⟩)
      · exact .inl ⟨b,Nat.le_trans u (low x b)⟩
      exact .inr ⟨v,sub x u⟩
    exact ih w

def pot (k : Nat) : List (Node α) → Nat
  | [] => 0
  | a::l => gap M B a.area (base B a.height k) + pot k l

def bill : List (Node α) → Nat
  | [] => 0
  | a::l => (M.r a.area - M.r (fun x => B x ∧ a.area x)) + bill l

variable (xs : List α) (full : ∀ x, x ∈ xs)
include full

theorem charge (ind : ∀ S, Sub S B → M.r S = sizeOfMask S xs)
    (a : Node α) (k : Nat) :
    tally (hit M B (k+1) a) xs + gap M B a.area (base B a.height k) ≤
      gap M B a.area (base B a.height (k+1)) := by
  apply cell M B xs full
  · rintro x ⟨b,u⟩; exact ⟨b,by unfold after; omega⟩
  · rintro x ⟨b,u⟩; unfold after at u; exact ⟨b,by split at u <;> omega⟩
  rw [ind _ (by simp only [Sub,join,base]; grind),ind _ (fun _ p => p.1),
      ind _ (by simp only [Sub,join,base]; grind),ind _ (fun _ p => p.1)]
  clear full ind
  induction xs with
  | nil => rfl
  | cons x t ih =>
    simp only [sizeOfMask,tally,join,base,after] at *
    by_cases e : a.area x <;> simp [e] at * <;> grind

theorem horizontal (ind : ∀ S, Sub S B → M.r S = sizeOfMask S xs)
    (k : Nat) (nodes : List (Node α)) :
    tally (fun y t => ∃ a ∈ nodes, hit M B (k+1) a y t) xs +
      pot M B k nodes ≤ pot M B (k+1) nodes := by
  induction nodes with
  | nil =>
    simp only [pot,List.not_mem_nil,false_and,exists_false]
    clear full ind
    induction xs <;> simp_all [tally]
  | cons a l ih =>
    have g := charge M B xs full ind a k
    let P := fun (s : List (Node α)) y t => ∃ z ∈ s, hit M B (k+1) z y t
    have u (ys : List α) : tally (P (a::l)) ys ≤
        tally (P l) ys + tally (hit M B (k+1) a) ys := by
      induction ys with
      | nil => exact Nat.le_refl _
      | cons y t ht =>
        have d (p : P (a::l) y t) : P l y t ∨ hit M B (k+1) a y t := by
          obtain ⟨z,m,b⟩ := p
          rcases List.mem_cons.mp m with rfl|e
          · exact .inr b
          exact .inl ⟨z,e,b⟩
        simp only [tally]; split <;> split <;> split <;> first | omega | grind
    specialize u xs
    unfold P at u
    rw [pot,pot]
    omega

def Supports (nodes : List (Node α)) :=
  ∀ y t, (∃ a, xs = a ++ y::t) → ¬B y →
    takeItem M allItems y t ∧ ∃ D f S, Path B h nodes y D f ∧
      M.r (add y S) ≤ M.r S ∧ ∀ x, S x →
        (x ∈ t ∧ D x) ∨ (B x ∧ h y ≤ f x)

theorem level (ind : ∀ S, Sub S B → M.r S = sizeOfMask S xs)
    (k : Nat) (nodes : List (Node α)) (cols : Supports M B h xs nodes) :
    sizeOfMask (fun y => ¬B y ∧ k+1 ≤ h y) xs + pot M B k nodes ≤
      sizeOfMask (fun y => B y ∧ k+1 ≤ h y) xs + pot M B (k+1) nodes := by
  let Y := fun y => ¬B y ∧ k+1 ≤ h y
  let H := base B h (k+1)
  let P := fun y t => ∃ a ∈ nodes, hit M B (k+1) a y t
  have cnt (ys : List α) (tail : ∃ a, xs = a ++ ys) :
      sizeOfMask Y ys + tally (pick M H allItems) ys ≤
        tally (takeItem M allItems) ys + tally P ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons y t ih =>
      obtain ⟨a,e⟩ := tail
      specialize ih ⟨a++[y],by simp [e]⟩
      have w (p : pick M H allItems y t) : takeItem M allItems y t :=
        ⟨trivial,Rank.smaller (fun _ v => Or.inr v) p.2⟩
      have z (b : Y y) := cols y t ⟨a,e⟩ b.1
      have hp (b : Y y) (p : pick M H allItems y t) : P y t := by
        obtain ⟨_,D,f,S,path,s,g⟩ := z b
        apply pivot M B h path p
        intro q
        apply Nat.not_lt_of_ge s
        apply Rank.smaller _ q.2
        intro x sx
        rcases g x sx with e|⟨bx,l⟩
        · exact .inr e
        exact .inl ⟨bx,Nat.le_trans b.2 l⟩
      simp only [sizeOfMask,tally] at ih ⊢
      grind
  have a := cnt xs ⟨[],rfl⟩
  have eq := total M H allItems xs
  rw [show pool H allItems xs = seen allItems xs by funext x; simp [pool,seen,full,allItems],
      ← greedy_rank,ind H (fun _ v => v.1)] at eq
  have z := horizontal M B xs full ind k nodes
  unfold P Y H base at *
  omega

theorem weighted (ind : ∀ S, Sub S B → M.r S = sizeOfMask S xs)
    (nodes : List (Node α)) (cols : Supports M B h xs nodes) (m : Nat) :
    mass h (fun y => ¬B y) xs m ≤ mass h B xs m + bill M B nodes := by
  have s (k : Nat) : mass h (fun y => ¬B y) xs k ≤
      mass h B xs k + pot M B k nodes := by
    induction k with
    | zero => simp [mass]
    | succ k ih =>
      have := level M B h xs full ind k nodes cols
      rw [mass,mass]
      omega
  apply Nat.le_trans (s m)
  apply Nat.add_le_add_left
  clear cols s
  induction nodes with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [pot,bill]
    apply Nat.add_le_add _ ih
    let A := a.area
    let C := fun x => B x ∧ A x
    let L := base B a.height m
    have g := dr M xs full (show Sub C (join L C) from fun _ v => .inr v) A
    rw [show join C A = A by funext x; simp [C,join],
        show join (join L C) A = join L A by funext x; simp [C,join]; grind] at g
    change M.r (join L A) - M.r (join L C) ≤ M.r A - M.r C
    omega
end

/-- Units on the interval (a,b] retained by an equally spaced grid. -/
def copies (m a b u : Nat) := (b+u)/m - (a+u)/m

theorem pathError {m : Nat} (pos : 0 < m) (a b u : Nat) :
    b < a + m * copies m a b u + m := by
  unfold copies
  rw [Nat.mul_sub]
  have := Nat.div_add_mod (a+u) m
  have := Nat.div_add_mod (b+u) m
  have := Nat.mod_lt (b+u) pos
  omega

def floors (m a : Nat) : Nat → Nat
  | 0 => 0
  | u+1 => floors m a u + (a+u)/m

private theorem slide (m a u : Nat) :
    floors m (a+1) u + a/m = floors m a u + (a+u)/m := by
  induction u with
  | zero => simp [floors]
  | succ u ih =>
    rw [floors,floors,show a+1+u = a+(u+1) by omega]
    omega

theorem mean {m : Nat} (pos : 0 < m) (a : Nat) : floors m a m = a := by
  induction a with
  | zero =>
    have z (u : Nat) (le : u ≤ m) : floors m 0 u = 0 := by
      induction u with
      | zero => rfl
      | succ u ih =>
        rw [floors,Nat.zero_add,Nat.div_eq_of_lt le,ih (by omega),Nat.add_zero]
    exact z m (by omega)
  | succ a ih =>
    have s := slide m a m
    rw [Nat.add_div_right a pos] at s
    omega

def volume (m a b : Nat) : Nat → Nat
  | 0 => 0
  | u+1 => volume m a b u + copies m a b u

theorem unbiased {m a b : Nat} (pos : 0 < m) (le : a ≤ b) :
    volume m a b m = b - a := by
  have eq (u : Nat) : volume m a b u + floors m a u = floors m b u := by
    induction u with
    | zero => rfl
    | succ u ih =>
      rw [volume,floors,floors,copies]
      have := Nat.div_le_div_right (c := m) (Nat.add_le_add_right le u)
      omega
  have e := eq m
  rw [mean pos,mean pos] at e
  omega

/-- Splits at coordinate prefixes. A distinct grid index must differ
in some coordinate, including when the pairs form only a partial matching. -/
def distance (x y : List Nat) : Nat :=
  match x,y with
  | a::u,b::v => (a-b)+(b-a)+distance u v
  | _,_ => 0

theorem separated {x y : List Nat} (len : x.length = y.length) (ne : x ≠ y) :
    1 ≤ distance x y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a x ih =>
    cases y with
    | nil => simp at len
    | cons b y =>
      rw [distance]
      by_cases e : a = b
      · subst b
        have h := ih (y := y) (by simpa using len) (by intro v; exact ne (v ▸ rfl))
        omega
      omega

theorem grid (pairs : List (List Nat × List Nat))
    (valid : ∀ p ∈ pairs, p.1.length = p.2.length ∧ p.1 ≠ p.2) :
    pairs.length ≤ (pairs.map (fun p => distance p.1 p.2)).sum := by
  induction pairs with
  | nil => simp
  | cons p l ih =>
    obtain ⟨e,n⟩ := valid p (by simp)
    specialize ih (fun a v => valid a (List.mem_cons_of_mem _ v))
    have := separated e n
    rw [List.length_cons,List.map_cons,List.sum_cons]
    omega
end LinearMatroid.ForestRivals
