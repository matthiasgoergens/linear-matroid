import LinearMatroid.ExpectedCollisions

namespace LinearMatroid.Runnable.TerminalPartition
open ClientIndex

def scan (r : List Nat → Nat) (x : Nat) (s : List Nat × List Nat) :
    Prog (ForInStep (List Nat × List Nat)) :=
  if r s.2 < r (x :: s.2) then pure (.yield (x :: s.1,x :: s.2))
  else pure (.yield (s.1,s.2))

def finishOne (r : List Nat → Nat) (t : List Nat × List Nat) (a : List Nat) :
    Prog (ForInStep (List Nat)) := do
  let order ← sortM t.2.length t.2
  let s ← forIn order (a,t.1) (scan r)
  pure (.yield s.1)

theorem scan_pure (r : List Nat → Nat) (L : List Nat) (a : List Nat × List Nat) :
    ∃ b, forIn L a (scan r) = (pure b : Prog _) := by
  induction L generalizing a with
  | nil => exact ⟨a,by rw [List.forIn_nil]⟩
  | cons x L ih =>
    rw [List.forIn_cons]
    unfold scan
    split
    · exact ih (x :: a.1,x :: a.2)
    exact ih (a.1,a.2)

theorem finish_spec (r : List Nat → Nat) (lt : Nat → Nat → Bool)
    (t : List Nat × List Nat) (a : List Nat) :
    (finishOne r t a).cost lt = (sortM t.2.length t.2).cost lt ∧
    ∃ b, (finishOne r t a).val lt = .yield b := by
  obtain ⟨b,h⟩ := scan_pure r ((sortM t.2.length t.2).val lt) (a,t.1)
  unfold finishOne
  rw [cost_bind,val_bind]
  simp only [h,cost_bind,val_bind,cost_pure,val_pure,Nat.add_zero]
  exact ⟨trivial,_,rfl⟩

theorem finish_cost (r : List Nat → Nat) (lt : Nat → Nat → Bool)
    (L : Endpoints) (a : List Nat) :
    (forIn L a (finishOne r)).cost lt = sortCost lt L := by
  induction L generalizing a with
  | nil => rw [List.forIn_nil]; rfl
  | cons t L ih =>
    obtain ⟨c,b,h⟩ := finish_spec r lt t a
    rw [List.forIn_cons,cost_bind,c,h]
    exact congrArg (_ + ·) (ih b)

def simulation (r : List Nat → Nat) (E anchors : List Nat) :=
  let H := heightOf anchors.length
  let f := forcedWords anchors H
  (play (simAsk (candidates r E f H) anchors H f) (tree r E f H)).run ⟨initial E f,0⟩

theorem total (r : List Nat → Nat) (E s : List Nat) (lt : Nat → Nat → Bool) :
    let a := (sortM s.length s).val lt
    (splitProg r E s).cost lt = (sortM s.length s).cost lt +
      ((simulation r E a).cost lt + sortCost lt (terminals r E a lt)) := by
  unfold splitProg
  rw [cost_bind]
  dsimp only
  rw [cost_bind,cost_bind,cost_pure,Nat.add_zero]
  exact congrArg (_ + ·) (congrArg (_ + ·) (finish_cost r lt _ []))


variable {r : List Nat → Nat} {w : Nat → Nat} {lt : Nat → Nat → Bool} {E s : List Nat}

def overhead (j n : Nat) := (105 + 16*j)*n + 12

/-- All three stages of the comparison program for a particular
sample, before the optional external certificate wrapper. -/
theorem split_cost (law : Lawful r) (ord : ∀ x y, lt x y = decide (w x < w y))
    (inj : ∀ x y, w x = w y → x = y) (nd : E.Nodup) (hs : s.Sublist E)
    {j : Nat} (big : E.length < 2^(2^j)) :
    2^j * (splitProg r E s).cost lt ≤
      2^j * (2^j*s.length + overhead j E.length) + collisions w s E := by
  let a := (sortM s.length s).val lt
  obtain ⟨perm,strict⟩ := sorted_sample ord inj (nd.sublist hs)
  have len := Nat.lt_of_le_of_lt hs.length_le big
  have bound : heightOf a.length ≤ 2^j := height_bound (perm.length_eq.symm ▸ len)
  have h1 := (sort_spec w lt ord s.length (2^j) s (Nat.le_refl _) (Nat.le_of_lt len)).2.2
  have h2 : 2 * (simulation r E a).cost lt ≤ 15 * (6+(j+1)) * E.length + 24 :=
    split_play_lawful law w lt ord a (strict.imp fun h => Nat.le_of_lt h)
      nd (forcedWords a (heightOf a.length)) (by rw [Nat.pow_succ]; have := Nat.two_pow_pos j; omega)
  have h3 := terminal_cost r nd ord strict bound
  rw [collisions_perm w perm (.refl E)] at h3
  have combined : (sortM s.length s).cost lt + (simulation r E a).cost lt + j*E.length ≤
      2^j*s.length + overhead j E.length := by
    unfold overhead
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one] at h2 ⊢
    omega
  rw [total,← Nat.add_assoc,Nat.mul_add]
  have h := Nat.mul_le_mul_left (2^j) combined
  rw [Nat.mul_add _ (_ + _) (j * E.length),← Nat.mul_assoc _ j] at h
  change 2^j * sortCost lt (terminals r E a lt) ≤ _ at h3
  change 2^j * (_ + (simulation r E a).cost lt) + 2^j * sortCost lt (terminals r E a lt) ≤ _
  omega

end LinearMatroid.Runnable.TerminalPartition
