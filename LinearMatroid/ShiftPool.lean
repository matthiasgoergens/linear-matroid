import Std

/-! Tests of adjacent flips from disjoint directions. A mask bit is true
if the corresponding pair is inspected. -/
namespace LinearMatroid.ShiftPool

/-- With decreasing scores, any other predecessor of the target came earlier. -/
theorem earlier {row other target best step : Nat}
    (hit : target = row + best) (alt : target = other + step)
    (exposed : step < best) : row < other := by omega

/-- A private coordinate excludes every XOR of the preceding columns. -/
theorem privateBit {α : Type} (b : α) (col : α → Bool)
    (one : col b = true) (xs : List (α → Bool)) (zero : ∀ x ∈ xs, x b = false) :
    xs.foldr (fun x y i => xor (x i) (y i)) (fun _ => false) ≠ col := by
  have aux : (xs.foldr (fun x y i => xor (x i) (y i)) (fun _ => false)) b = false := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp [zero x (by simp), ih (fun x h => zero x (by simp [h]))]
  intro eq
  rw [eq, one] at aux
  contradiction

def ones : List Bool → Nat
  | [] => 0
  | x :: xs => (if x then 1 else 0) + ones xs

/-- Two flip vectors agree at every visible position. -/
inductive Same : List Bool → List Bool → List Bool → Prop
  | nil : Same [] [] []
  | step {m x y a b c} (h : m = true → x = y) (tail : Same a b c) :
      Same (m :: a) (x :: b) (y :: c)

theorem gap {a b c} (h : Same a b c) :
    ones c + ones a ≤ ones b + a.length := by
  induction h with
  | nil => decide
  | @step m x y a b c eq _ ih =>
    cases m <;> cases x <;> cases y <;> simp_all [ones] <;> omega

theorem hide (a : List Bool) (k g : Nat) (room : k + g ≤ a.length)
    (holes : ones a + g ≤ a.length) :
    ∃ b c, Same a b c ∧ ones b = k ∧ ones c = k+g := by
  induction a generalizing k g with
  | nil =>
    simp [ones] at *
    exact ⟨[], [], .nil, by simp [ones, *]⟩
  | cons m a ih =>
    simp only [ones, List.length_cons] at room holes
    by_cases spare : k+g ≤ a.length ∧ ones a+g ≤ a.length
    · obtain ⟨b,c,h,l,r⟩ := ih k g spare.1 spare.2
      exact ⟨false::b,false::c,.step (fun _ => rfl) h,by simp [ones,l,r]⟩
    by_cases useHole : m = false ∧ 0 < g
    · obtain ⟨b,c,h,l,r⟩ := ih k (g-1) (by omega) (by omega)
      exact ⟨false::b,true::c,.step (by simp [useHole.1]) h,by simp [ones,l,r]; omega⟩
    have bound : ones a ≤ a.length := by
      clear ih spare room holes
      induction a with
      | nil => decide
      | cons x xs ih => cases x <;> simp [ones] <;> omega
    have need : 0 < k ∧ ones a+g ≤ a.length := by
      cases m <;> simp_all <;> omega
    obtain ⟨b,c,h,l,r⟩ := ih (k-1) g (by omega) need.2
    exact ⟨true::b,true::c,.step (fun _ => rfl) h,by simp [ones,l,r]; omega⟩

def Separates (a : List Bool) (k g : Nat) :=
  ∀ b c, Same a b c → ones b ≤ k → k+g ≤ ones c → False

theorem cutoff (a : List Bool) (k g : Nat) (room : k+g ≤ a.length) :
    Separates a k g ↔ a.length < ones a + g := by
  constructor
  · intro sep
    apply Nat.lt_of_not_ge
    intro holes
    obtain ⟨b,c,h,l,r⟩ := hide a k g room holes
    exact sep b c h (by omega) (by omega)
  · intro size b c h lo hi
    have := gap h
    omega

theorem total (as : List (List Bool)) (k g : Nat)
    (valid : ∀ a ∈ as, k+g ≤ a.length ∧ Separates a k g) :
    as.length * (k+1) ≤ (as.map ones).sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    obtain ⟨room,sep⟩ := valid a (by simp)
    have := (cutoff a k g room).mp sep
    have rest := ih (fun b hb => valid b (by simp [hb]))
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul, List.map_cons, List.sum_cons]
    omega

end LinearMatroid.ShiftPool
