import LinearMatroid.SwapLink

/-! A local answer depends on the set of predecessors of its label.
Apply this to differences of two greedy runs on the same order. -/
namespace LinearMatroid.ChangeScan
open SwapComponents SwapLink
variable {α β : Type} {P : α → α → Prop} {f : Mask α → α → β}

def sensitive (f : Mask α → α → β) (P : α → α → Prop) (x y : α) :=
  x ≠ y ∧ ∃ I, ideal P I ∧ avail P I x ∧ avail P I y ∧ f I x ≠ f (add y I) x

inductive Path (P : α → α → Prop) : Mask α → Mask α → Prop
  | nil (I) : Path P I I
  | snoc {I J y} : Path P I J → avail P J y → Path P I (add y J)

/-- Changing only irrelevant predecessors leaves the local answer unchanged. -/
theorem outside {x : α} {I J : Mask α} (path : Path P I J)
    (base : ideal P I) (a : avail P I x) (fresh : ¬J x)
    (off : ∀ y, J y → ¬I y → ¬sensitive f P x y) : f I x = f J x := by
  suffices h : f I x = f J x ∧ ideal P J ∧ avail P J x ∧ Sub I J from h.1
  induction path with
  | nil => exact ⟨rfl,base,a,fun _ h => h⟩
  | @snoc J y _ b ih =>
    obtain ⟨eq,i,v,s⟩ := ih (fun h => fresh (.inr h)) (fun z h => off z (.inr h))
    have ne : x ≠ y := fun e => fresh (.inl e)
    refine ⟨eq.trans ?_,plus i b,more v ne,fun z h => .inr (s z h)⟩
    exact Classical.byContradiction fun d =>
      off y (.inl rfl) (fun h => b.1 (s _ h)) ⟨ne,J,i,v,b,d⟩

def diff (M N : Rank α) (I : Mask α) (x : α) : Int :=
  ((M.r (add x I) : Int) - M.r I) - ((N.r (add x I) : Int) - N.r I)

theorem cancellation (M N : Rank α) (I : Mask α) (x y : α) :
    diff M N I x - diff M N (add y I) x =
    diff M N I y - diff M N (add x I) y := by
  have comm : add y (add x I) = add x (add y I) := by
    funext z; simp [add,or_left_comm]
  unfold diff
  rw [comm]
  omega

/-- Concatenate legal intervals and select the orientation of each marked
pair independently. Score counts the nonzero changes. -/
def unitCost (v : Int) : Nat := if v = 0 then 0 else 1

variable {g : Mask α → α → Int}

inductive Run (P : α → α → Prop) (g : Mask α → α → Int) :
    Mask α → Mask α → Nat → Prop
  | nil (I) : Run P g I I 0
  | step {I J K a b} : Run P g I J a → Run P g J K b → Run P g I K (a+b)
  | one {I x} : avail P I x → Run P g I (add x I) (unitCost (g I x))

inductive Packing (P : α → α → Prop) (g : Mask α → α → Int) :
    Mask α → Mask α → Nat → Prop
  | plain {I J} : Path P I J → Packing P g I J 0
  | join {I J K a b} : Packing P g I J a → Packing P g J K b → Packing P g I K (a+b)
  | pair {I x y} : avail P I x → avail P I y → x ≠ y → g I x ≠ g (add y I) x →
      Packing P g I (add y (add x I)) 1

theorem realise {I J k} (p : Packing P g I J k) : ∃ c, Run P g I J c ∧ k ≤ c := by
  induction p with
  | plain path =>
    induction path with
    | nil => exact ⟨_,.nil _,Nat.le_refl _⟩
    | snoc _ b ih =>
      obtain ⟨c,r,_⟩ := ih
      exact ⟨_,.step r (.one b),Nat.zero_le _⟩
  | join _ _ left right =>
    obtain ⟨_,r,h⟩ := left
    obtain ⟨_,s,i⟩ := right
    exact ⟨_,.step r s,Nat.add_le_add h i⟩
  | @pair I x y a b ne change =>
    by_cases z : g I x = 0
    · have comm : add y (add x I) = add x (add y I) := by
        funext u; simp [add,or_left_comm]
      rw [comm]
      refine ⟨_,.step (.one b) (.one (more a ne)),?_⟩
      have nz : g (add y I) x ≠ 0 := fun e => change (z.trans e.symm)
      simp [unitCost,nz]
    · refine ⟨_,.step (.one a) (.one (more b (Ne.symm ne))),?_⟩
      simp [unitCost,z]

/-- Charge one unit per label per active median partition.
The capacities are padded to a power of two. -/
inductive Scan : Nat → Nat → Nat → Prop
  | stop (m s) : Scan m s 0
  | fork {m s l r a b : Nat} : Scan m l a → Scan m r b →
      l + r ≤ s → 1 ≤ s → Scan (2*m) s (2*m + a + b)

theorem tail {m s c : Nat} (t : Scan m s c) : c ≤ 2*m*s := by
  induction t with
  | stop => omega
  | @fork m s l r a b _ _ sub live left right =>
    have u := Nat.mul_le_mul_left (2*m) sub
    rw [Nat.mul_add] at u
    have v := Nat.mul_le_mul_left (2*m) live
    rw [Nat.mul_one] at v
    rw [Nat.mul_assoc 2 (2*m) s]
    omega

theorem levels {m s c : Nat} (t : Scan m s c) (d w : Nat) (eq : m = 2^d*w) :
    c ≤ m*d + 2*w*s := by
  induction t generalizing d with
  | stop => omega
  | @fork m s l r a b tl tr sub live left right =>
    cases d with
    | zero =>
      simp only [Nat.pow_zero,Nat.one_mul] at eq
      subst w
      simpa using tail (Scan.fork tl tr sub live)
    | succ d =>
      rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc] at eq
      have h : m = 2^d*w := by omega
      specialize left d h
      specialize right d h
      have u := Nat.mul_le_mul_left (2*w) sub
      rw [Nat.mul_add] at u
      rw [Nat.mul_succ,Nat.mul_assoc 2 m d]
      omega

end LinearMatroid.ChangeScan
