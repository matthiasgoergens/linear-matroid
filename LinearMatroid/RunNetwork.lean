import LinearMatroid.RunBatch

/-! Switching paths through a common vertex certifies all the
cross comparisons needed in a hindsight group. -/
namespace LinearMatroid.RunNetwork

inductive Walk {V : Type} (wire : V → V → Prop) (a : V) : V → Prop where
  | stop : Walk wire a a
  | step {b c} : Walk wire a b → wire b c → Walk wire a c

variable {V E : Type} {wire : V → V → Prop}

theorem splice {a b c : V} (p : Walk wire a b) (q : Walk wire b c) :
    Walk wire a c := by
  induction q with
  | stop => exact p
  | step _ edge ih => exact .step ih edge

/-- If every path from a to c meets a hub, split one there.
The suffix strictly after the hub is free of hubs. -/
inductive Clear {V : Type} (wire : V → V → Prop) (hub : V → Prop)
    (a : V) : V → Prop where
  | stop : Clear wire hub a a
  | step {b c} : Clear wire hub a b → wire b c → ¬ hub c → Clear wire hub a c

theorem clearWalk {hub : V → Prop} {a b : V} (p : Clear wire hub a b) :
    Walk wire a b := by
  induction p with
  | stop => exact .stop
  | step _ e _ ih => exact .step ih e

theorem lastHub (hub : V → Prop) {a c : V} (p : Walk wire a c) :
    (¬ hub a ∧ Clear wire hub a c) ∨
    ∃ h, hub h ∧ Walk wire a h ∧ Clear wire hub h c := by
  induction p with
  | stop =>
    by_cases h : hub a
    · exact .inr ⟨a,h,.stop,.stop⟩
    · exact .inl ⟨h,.stop⟩
  | @step b c path edge ih =>
    by_cases h : hub c
    · exact .inr ⟨c,h,.step path edge,.stop⟩
    rcases ih with ⟨ha,q⟩ | ⟨u,hu,r,q⟩
    · exact .inl ⟨ha,.step q edge h⟩
    · exact .inr ⟨u,hu,r,.step q edge h⟩

theorem protect (src dst : E → V) (pos : E → Nat) (hub : V → Prop)
    (sound : ∀ b z, Walk wire (src b) (dst z) → pos b < pos z)
    {b latest z : E} {h : V} (le : pos b ≤ pos latest)
    (pre : Walk wire (src latest) h) (post : Clear wire hub h (dst z)) :
    pos b < pos z :=
  Nat.lt_of_le_of_lt le (sound _ _ (splice pre (clearWalk post)))

/-- A row minimising last winner among tight rows through y
is cheap whenever any such witness is cheap. -/
theorem rowPrice {R : Type} (contains : R → E → Prop) (tight : R → Prop)
    (price : R → Nat) (pos : E → Nat) (y : E) (chosen witness : R)
    (best : ∀ r, tight r → contains r y → price chosen ≤ price r)
    (ht : tight witness) (inRow : contains witness y)
    (early : price witness < pos y) : price chosen < pos y :=
  Nat.lt_of_le_of_lt (best _ ht inRow) early

end LinearMatroid.RunNetwork
