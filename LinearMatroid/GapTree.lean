import LinearMatroid.PriceChain

namespace LinearMatroid.GapTree

inductive Shape
  | leaf
  | fork (l r : Shape)
open Shape

def size : Shape → Nat
  | leaf => 0
  | fork l r => size l + size r + 1

def code : Shape → List Bool
  | leaf => [false]
  | fork l r => true :: (code l ++ code r)

theorem bits (t : Shape) : (code t).length = 2 * size t + 1 := by
  induction t <;> simp [code,size, *] <;> omega

theorem prefixFree (x y : Shape) (s t : List Bool)
    (eq : code x ++ s = code y ++ t) : x = y ∧ s = t := by
  induction x generalizing y s t with
  | leaf => cases y <;> simp [code] at * <;> assumption
  | fork a b ha hb =>
    cases y with
    | leaf => simp [code] at eq
    | fork c d =>
      simp only [code,List.cons_append,List.cons.injEq,List.append_assoc] at eq
      obtain ⟨rfl,h⟩ := ha c _ _ eq.2
      obtain ⟨rfl,rfl⟩ := hb d _ _ h
      exact ⟨rfl,rfl⟩

/-- (slot, number of free ranks to its left within this gap).
Only insertions are recorded. Misses leave the state unchanged. -/
abbrev Trace := List (Nat × Nat)

inductive Legal : List Nat → Trace → Prop
  | stop (g) : Legal g []
  | step (p q : List Nat) (l r : Nat) (rest : Trace)
      (next : Legal (p ++ l :: r :: q) rest) :
      Legal (p ++ (l+r+1) :: q) ((p.length,l) :: rest)

inductive Plays : List Shape → Trace → Prop
  | stop (g) : Plays g []
  | step (p q : List Shape) (l r : Shape) (rest : Trace)
      (next : Plays (p ++ l :: r :: q) rest) :
      Plays (p ++ fork l r :: q) ((p.length,size l) :: rest)

def comb : Nat → Shape
  | 0 => leaf
  | n+1 => fork (comb n) leaf

theorem fill (n : Nat) : size (comb n) = n := by
  induction n <;> simp [comb,size, *]

theorem forest {g : List Nat} {s : Trace} (run : Legal g s) :
    ∃ f, f.map size = g ∧ Plays f s := by
  induction run with
  | stop g => exact ⟨g.map comb, by simp [List.map_map,Function.comp_def,fill], .stop _⟩
  | step p q l r rest _ ih =>
    obtain ⟨f,eq,h⟩ := ih
    obtain ⟨a,b,rfl,ha,hb⟩ := List.map_eq_append_iff.mp eq
    cases b with
    | nil => simp at hb
    | cons x b =>
      cases b with
      | nil => simp at hb
      | cons y b =>
        simp only [List.map_cons,List.cons.injEq] at hb
        have len : a.length = p.length := by simp [← ha]
        refine ⟨a ++ fork x y :: b, by simp [size,ha,hb.1,hb.2.1,hb.2.2], ?_⟩
        simpa only [len,hb.1] using Plays.step a b x y rest h

theorem advice {n : Nat} {s : Trace} (h : Legal [n] s) :
    ∃ t, size t = n ∧ (code t).length = 2*n+1 ∧ Plays [t] s := by
  obtain ⟨f,eq,ok⟩ := forest h
  cases f with
  | nil => simp at eq
  | cons x l =>
    simp at eq
    exact ⟨x,eq.1,by rw [bits,eq.1],by simpa [eq.2] using ok⟩

theorem budget (b n h d R : Nat)
    (ticket : (2^b)^d ≤ 2^n * 2^h * 2^(2*n+1))
    (rows : b * R ≤ 3*n + h) :
    b * (d + R) ≤ 6*n + 2*h + 1 := by
  have := PriceChain.bill _ _ _ _ _ _ ticket rows
  omega

end LinearMatroid.GapTree
