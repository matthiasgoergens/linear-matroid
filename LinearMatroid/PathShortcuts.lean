import Std

/-! Minimum paid steps on a path with free forward shortcuts. A probe at
level b asks if some shortcut starts at a prefix of cost at most b.
The price implementation uses one cached maximum per level. -/
namespace LinearMatroid.PathShortcuts

variable (free : Nat → Nat → Prop)

/-- Boundary i precedes step i. A shortcut i to j covers steps i through j. -/
inductive Reach : Nat → Nat → Prop where
  | start : Reach 0 0
  | pay {j d} : Reach j d → Reach (j+1) (d+1)
  | skip {i j d} : Reach i d → i ≤ j → free i j → Reach (j+1) d

def best (j d : Nat) := Reach free j d ∧ ∀ e, Reach free j e → d ≤ e

def hit (j b : Nat) := ∃ i d, i ≤ j ∧ best free i d ∧ d ≤ b ∧ free i j

/-- The Boolean probe is charged once for every visited level. -/
def scan (probe : Nat → Bool) : Nat → Nat × Nat
  | 0 => if probe 0 then (0,1) else (1,1)
  | b+1 => if probe (b+1) then
      let r := scan probe b
      (r.1,r.2+1)
    else (b+2,1)

theorem scan_spec (probe : Nat → Bool) (mono : ∀ a b, a ≤ b → probe a = true → probe b = true) (b : Nat) :
    let r := scan probe b
    r.1 ≤ b+1 ∧ r.2 + r.1 ≤ b+2 ∧ (r.1 ≤ b → probe r.1 = true) ∧
      ∀ e, e < r.1 → e ≤ b → probe e = false := by
  induction b with
  | zero =>
    simp only [scan]
    split <;> simp_all <;> grind
  | succ b ih =>
    simp only [scan]
    split
    · dsimp at *
      grind
    · dsimp
      grind

def run (probe : Nat → Nat → Bool) : Nat → Nat × Nat
  | 0 => (0,0)
  | j+1 =>
    let prev := run probe j
    let r := scan (probe j) prev.1
    (r.1, prev.2 + r.2)

theorem optimal (probe : Nat → Nat → Bool)
    (ok : ∀ j b, probe j b = true ↔ hit free j b) (n : Nat) :
    best free n (run probe n).1 ∧ (run probe n).2 + (run probe n).1 ≤ 2*n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact ⟨⟨.start,fun _ _ => Nat.zero_le _⟩, by simp [run]⟩
    | succ j =>
      obtain ⟨⟨prev,minimal⟩,bill⟩ := ih j (by omega)
      have mono : ∀ a b, a ≤ b → probe j a = true → probe j b = true := by
        intro a b ab ha
        obtain ⟨i,d,ij,h,da,f⟩ := (ok j a).mp ha
        exact (ok j b).mpr ⟨i,d,ij,h,Nat.le_trans da ab,f⟩
      let r := scan (probe j) (run probe j).1
      obtain ⟨cap,cost,yes,no⟩ := scan_spec (probe j) mono (run probe j).1
      change best free (j+1) r.1 ∧ (run probe j).2 + r.2 + r.1 ≤ 2*(j+1)
      have low : ∀ i, i ≤ j → free i j → r.1 ≤ (run probe i).1 := by
        intro i ij f
        apply Nat.le_of_not_lt
        intro h
        have pos := (ok j (run probe i).1).mpr
          ⟨i,_,ij,(ih i (by omega)).1,Nat.le_refl _,f⟩
        have neg := no _ h (by unfold r at h; omega)
        simp [pos] at neg
      refine ⟨⟨?_,?_⟩,by unfold r; omega⟩
      · by_cases h : r.1 ≤ (run probe j).1
        · obtain ⟨i,d,ij,hd,dr,f⟩ := (ok j r.1).mp (yes h)
          have le := (ih i (by omega)).1.2 d hd.1
          have eq : r.1 = d := by have := low i ij f; omega
          rw [eq]
          exact .skip hd.1 ij f
        · have eq : r.1 = (run probe j).1 + 1 := by unfold r at *; omega
          rw [eq]
          exact .pay prev
      · intro e he
        cases he with
        | pay prior => exact Nat.le_trans cap (Nat.succ_le_succ (minimal _ prior))
        | @skip i _ _ prior ij f =>
          exact Nat.le_trans (low i ij f) ((ih i (by omega)).1.2 _ prior)

end LinearMatroid.PathShortcuts

namespace LinearMatroid.PathShortcuts

/-- Tiling from boundary s, with a fixed set of enabled payments. -/
inductive Tile (edge : Nat → Nat → Prop) (enabled : Nat → Prop) (s : Nat) :
    Nat → Prop where
  | start : Tile edge enabled s s
  | pay {j} : Tile edge enabled s j → enabled j → Tile edge enabled s (j+1)
  | skip {l j} : Tile edge enabled s l → l ≤ j → edge l j →
      Tile edge enabled s (j+1)

/-- The first reachable start above threshold can be visited even if
the original route jumped past it. No extra payments are enabled. -/
theorem splice {edge : Nat → Nat → Prop} {enabled : Nat → Prop}
    {i m : Nat} (full : Tile edge enabled 0 m) (le : i ≤ m)
    (jump : ∀ l j, Tile edge enabled 0 l → l < i → i ≤ j → edge l j → edge i j) :
    Tile edge enabled i m := by
  induction full with
  | start =>
    have h : i = 0 := by omega
    subst i
    exact .start
  | @pay j _ ok ih =>
    by_cases e : i = j+1
    · rw [e]; exact .start
    exact .pay (ih (by omega)) ok
  | @skip l j before lj f ih =>
    by_cases e : i = j+1
    · rw [e]; exact .start
    by_cases h : i ≤ l
    · exact .skip (ih h) lj f
    exact .skip .start (by omega) (jump l j before (by omega) (by omega) f)

theorem priceSplice (x y : Nat → Nat) (enabled : Nat → Prop) (t i m : Nat)
    (first : ∀ l, Tile (fun a b => y b < x a) enabled 0 l → l < i → x l ≤ t)
    (high : t < x i) (le : i ≤ m)
    (full : Tile (fun a b => y b < x a) enabled 0 m) :
    Tile (fun a b => y b < x a) enabled i m := by
  refine splice full le ?_
  intro l j prior lt _ h
  have := first l prior lt
  omega

/-- Ranks encode comparisons. Zero is the empty maximum.
A pair consists of the worst threshold among blocked tails and among all tails. -/
abbrev Prices := Nat × Nat

def join (a b : Prices) : Prices := (max a.1 b.1, max a.2 b.2)

def prepend (x y : Nat) (enabled : Bool) (p : Prices) : Prices :=
  let t := max p.1 (min y p.2)
  let bad := if enabled then p.1 else t
  (if x < bad then bad else 0, t)

/-- Singleton threshold t with ordinary entry flag e. -/
def single (e : Bool) (t : Nat) : Prices := (if e then 0 else t,t)

theorem one (x y t : Nat) (enabled e : Bool)
    (strict : x ≠ t) (different : x ≠ y) :
    let u := if e then min y t else t
    prepend x y enabled (single e t) =
      single ((enabled && e) || decide (u < x)) u := by
  cases enabled <;> cases e <;> simp [prepend,single] <;> (repeat' split) <;> omega

theorem distribute (x y : Nat) (enabled : Bool) (p q : Prices) :
    prepend x y enabled (join p q) =
      join (prepend x y enabled p) (prepend x y enabled q) := by
  cases enabled <;> simp [prepend,join] <;> constructor <;> (repeat' split) <;> omega

end LinearMatroid.PathShortcuts
