import LinearMatroid.LocalRecord

namespace LinearMatroid.SlackCode

/-- A large shattered set would give an unaffordable prediction even
if the predicted set were vanishingly small compared with the input. -/
theorem exclude (size paid wrong : Rat) (pos : 0 < size)
    (cheap : paid ≤ size/10) (accurate : wrong ≤ size/64)
    (record : 1735/10000*size ≤ paid + 2001/1000*wrong) : False := by
  grind

/-- Reverse levels cost (j+1)/2^(j+1) per unit of slack under a
uniform shift. The unused tail has a closed form. -/
def charge : Nat → Rat
  | 0 => 0
  | j+1 => charge j + ((j : Rat)+1)*(1/2 : Rat)^(j+1)

theorem geometric (j : Nat) :
    charge j + ((j : Rat)+2)*(1/2:Rat)^j = 2 := by
  induction j with
  | zero => simp [charge]; grind
  | succ j ih =>
    rw [charge, Rat.pow_succ, Rat.natCast_add]
    grind

theorem budget (j : Nat) : charge j ≤ 2 := by
  have := geometric j
  have hj : 0 ≤ (j:Rat) := Rat.natCast_nonneg
  have pos := Rat.mul_nonneg (show 0 ≤ (j : Rat)+2 by grind)
    (show 0 ≤ (1/2:Rat)^j by
      clear this hj
      induction j with
      | zero => simp; grind
      | succ j h => rw [Rat.pow_succ]; exact Rat.mul_nonneg h (by grind))
  grind

/-- A bit string describes both an input set and a set of coordinates. -/
def Word : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Word n

def agrees : (n : Nat) → Word n → Word n → Word n → Prop
  | 0, _, _, _ => True
  | n+1, mask, x, z => (mask.1 = true → x.1 = z.1) ∧ agrees n mask.2 x.2 z.2

/-- One injective code works for every sublevel family of f. The
support of the codeword is shattered at the input's own price. -/
theorem compress (n : Nat) (f : Word n → Rat) :
    ∃ code : Word n → Word n, (∀ x y, code x = code y → x = y) ∧
      ∀ x z, ∃ y, f y ≤ f x ∧ agrees n (code x) y z := by
  induction n with
  | zero =>
    refine ⟨id, fun _ _ h => h, fun x _ => ⟨x, ?_, trivial⟩⟩
    exact Rat.le_refl
  | succ n ih =>
    change (Bool × Word n → Rat) at f
    let flip (u : Word n) := decide (f (true,u) < f (false,u))
    let g (b : Bool) (u : Word n) := f (b ^^ flip u, u)
    have low (u : Word n) (b : Bool) : f (b,u) ≤ g true u := by
      unfold g flip
      by_cases hh : f (true,u) < f (false,u) <;> cases b <;> simp [hh] <;> grind
    have undo (u : Word n) (b : Bool) : g (b ^^ flip u) u = f (b,u) := by
      unfold g
      cases flip u <;> cases b <;> rfl
    obtain ⟨c, inj, good⟩ := Classical.skolem.mp (fun b => ih (g b)) |>.imp
      (fun _ h => And.intro (fun b => (h b).1) (fun b => (h b).2))
    let enc (x : Bool × Word n) : Bool × Word n :=
      (x.1 ^^ flip x.2, c (x.1 ^^ flip x.2) x.2)
    refine ⟨enc, ?_, ?_⟩
    · rintro ⟨b,u⟩ ⟨d,v⟩ h
      change enc (b,u) = enc (d,v) at h
      simp only [enc, Prod.mk.injEq] at h
      have eq := h.2
      rw [← h.1] at eq
      have := inj _ _ _ eq
      subst v
      have := h.1
      have bd : b = d := by cases b <;> cases d <;> cases ex : flip u <;> simp [ex] at this ⊢
      rw [bd]
    · rintro ⟨b,u⟩ ⟨d,v⟩
      obtain ⟨w,le,hit⟩ := good (b ^^ flip u) u v
      rw [undo] at le
      simp only [enc,agrees]
      cases e : b ^^ flip u with
      | false =>
        rw [e] at le hit
        exact ⟨(false ^^ flip w,w), le, by simp, hit⟩
      | true =>
        rw [e] at le hit
        exact ⟨(d,w), Rat.le_trans (low w d) le, fun _ => rfl, hit⟩

/-- A prediction on a slice transfers using only its local disagreement.
Here d is shattered size, p the population selected by growing balls. -/
theorem transfer (d p paid localError globalError mismatch : Rat)
    (hd : 0 < d) (population : d ≤ 2*p) (cheap : paid ≤ p/10)
    (accurate : localError ≤ p/128)
    (triangle : globalError ≤ localError + mismatch)
    (record : 1735/10000*p ≤ paid + 2001/1000*globalError) :
    d < 256*mismatch := by
  apply Classical.byContradiction
  intro h
  exact exclude p paid globalError (by grind) cheap (by grind) record

/-- The two local charges on a whole level collapse to the distances
of its two endpoints from the common reference answer. -/
theorem layer (before after splitCost : Rat)
    (movement : 2*splitCost ≤ before + after)
    (nonneg : 0 ≤ after) :
    2*(before + splitCost) ≤ 3*(before + after) := by grind

end LinearMatroid.SlackCode
