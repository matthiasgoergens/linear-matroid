import LinearMatroid.MatchingAdvice
import LinearMatroid.PlantedSplit

/-! Hidden level of a packet hierarchy. At a split, an interleaving and
a cross matching on positions are the same data as a pairing of positions
and one orientation bit per pair. The orientation count lets us fix the
cross matchings before seeing the test order. -/
namespace LinearMatroid.PlantedLevel
open ForestCount MatchingAdvice

variable {α : Type}

/-- One matching of positions without its directions. -/
structure Pairing (α : Type) where
  mate : α → α
  inv : ∀ i, mate (mate i) = i
  diff : ∀ i, mate i ≠ i

/-- Which side of the split occupies each slot of the test permutation. -/
structure Shuffle (p : Pairing α) where
  side : α → Bool
  cross : ∀ i, side (p.mate i) = !side i

/-- Addresses number the unordered pairs, not their orientations. -/
structure Address (p : Pairing α) (ι : Type) where
  index : α → ι
  rep : ι → α
  same : ∀ i, index (p.mate i) = index i
  back : ∀ j, index (rep j) = j
  all : ∀ i, rep (index i) = i ∨ rep (index i) = p.mate i

variable {ι : Type} {p : Pairing α}

def read (a : Address p ι) (s : Shuffle p) (j : ι) := s.side (a.rep j)

open Classical in
noncomputable def write (a : Address p ι) (f : ι → Bool) : Shuffle p where
  side i := if a.rep (a.index i) = i then f (a.index i) else !f (a.index i)
  cross i := by
    rw [a.same]
    have := p.diff i
    rcases a.all i with h|h <;> simp [h,this,Ne.symm this]

theorem read_write (a : Address p ι) (f : ι → Bool) : read a (write a f) = f := by
  funext i
  simp [read,write,a.back]

theorem write_read (a : Address p ι) (s : Shuffle p) : write a (read a s) = s := by
  have e : (write a (read a s)).side = s.side := by
    funext i
    have := p.diff i
    rcases a.all i with h|h <;> simp [read,write,h,this,s.cross]
  have ext (u v : Shuffle p) (h : u.side = v.side) : u = v := by
    cases u; cases v; simp_all
  exact ext _ _ e

def good (k : Nat) (x : Bits) : Nat :=
  if errors (fun _ => false) x ≤ k then 1 else 0

/-- In 16p fair bits the fraction with at most 2p errors is ≤ 2^(-4p). -/
theorem ball (p : Nat) :
    2^(4*p) * mass (words (16*p)) (good (2*p)) ≤ (words (16*p)).length := by
  let f : Forecast := fun _ => false
  have aux (xs : List Bits) (h : ∀ x ∈ xs, x.length = 16*p) :
      2^(14*p) * mass xs (good (2*p)) ≤ mass xs (reward f) := by
    induction xs with
    | nil => simp [mass]
    | cons a l ih =>
      have e := balance f a
      rw [h a (by simp)] at e
      have d : 2^(14*p) * good (2*p) a ≤ reward f a := by
        unfold good
        split
        · next b =>
          rw [Nat.mul_one]
          apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (errors f a))
          rw [e,← Nat.pow_add]
          apply Nat.pow_le_pow_right (by decide)
          change errors f a ≤ 2*p at b
          omega
        · simp
      have u := ih (fun x hx => h x (by simp [hx]))
      simp only [mass,List.map_cons,List.sum_cons,Nat.mul_add] at u ⊢
      omega
  have r := aux _ (full (16*p))
  rw [budget] at r
  have t : 3^(16*p) ≤ 2^(26*p) := by
    rw [Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  rw [ForestCount.size]
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (10*p))
  rw [← Nat.mul_assoc,← Nat.pow_add,← Nat.pow_add,
      show 10*p + 4*p = 14*p by omega,show 10*p + 16*p = 26*p by omega]
  exact Nat.le_trans r t

/-- Fix the auxiliary matchings once. For every orientation string
there must be the same number of completions, expressed as an exact
count identity for test functions. -/
theorem fixMatching {A B : Type} (choices : List A) (orders : List B)
    (ne : choices ≠ []) (p copies : Nat) (orient : A → B → Bits)
    (uniform : ∀ g : Bits → Nat,
      mass choices (fun a => mass orders (fun z => g (orient a z))) =
      copies * mass (words (16*p)) g) :
    ∃ a ∈ choices, 2^(4*p) * mass orders (fun z => good (2*p) (orient a z))
      ≤ orders.length := by
  have n : choices.length * orders.length = copies * (words (16*p)).length := by
    simpa [mass,List.map_const'] using uniform (fun _ => 1)
  have upper := Nat.mul_le_mul_left copies (ball p)
  rw [← n,Nat.mul_left_comm,← uniform] at upper
  let cost := fun a => mass orders (fun z => good (2*p) (orient a z))
  apply Classical.byContradiction
  intro h
  have lower (l : List A) (sub : l ⊆ choices) :
      l.length * (orders.length + 1) ≤ 2^(4*p) * mass l cost := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have x : orders.length < 2^(4*p) * cost a := Nat.lt_of_not_ge (fun u => h ⟨a, sub (by simp),u⟩)
      have y := ih (fun _ hy => sub (List.mem_cons_of_mem _ hy))
      simp only [mass,List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul,Nat.mul_add] at x y ⊢
      omega
  have low := lower choices (fun _ hx => hx)
  rw [Nat.mul_add,Nat.mul_one] at low
  have := List.length_pos_iff.mpr ne
  unfold cost at low
  omega

end LinearMatroid.PlantedLevel
