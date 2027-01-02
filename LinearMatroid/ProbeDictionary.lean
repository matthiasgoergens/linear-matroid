import LinearMatroid.ScanTotals

/-! Replay comparisons through representatives, with no sorted order
in the message. Parallel edges and loops are allowed. -/
namespace LinearMatroid.ProbeDictionary
open ScanTotals
variable {α : Type}

def pick (w : α → Nat) (e : α × α) : α :=
  if w e.1 ≤ w e.2 then e.1 else e.2

def vote (x : α) : Change α := ⟨[x], []⟩

/-- Multiset of cheaper endpoints identifies each cheaper endpoint.
The competing choice need only respect incidence. -/
theorem decode (w : α → Nat) (strict : ∀ x y, w x = w y → x = y)
    (es : List (α × α)) (b : α × α → α)
    (valid : ∀ e ∈ es, b e = e.1 ∨ b e = e.2)
    (counts : (es.map (pick w)).Perm (es.map b)) :
    ∀ e ∈ es, pick w e = b e := by
  have optimal (e : α × α) (inE : e ∈ es) (h : vote (pick w e) ≠ vote (b e)) :
      delta w (vote (pick w e)) < delta w (vote (b e)) := by
    have ne : pick w e ≠ b e := fun a => h (congrArg vote a)
    have v := valid e inE
    have t := strict e.1 e.2
    simp only [delta, cost, vote, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    unfold pick at ne ⊢
    grind
  have flat (xs : List (α × α)) (f : α × α → α) :
      xs.flatMap (fun e => [f e]) = xs.map f := by
    induction xs <;> simp_all only [List.flatMap_nil, List.map_nil, List.flatMap_cons,
      List.singleton_append, List.map_cons]
  have equality := ScanTotals.decode w (fun e => vote (pick w e))
    (fun e => vote (b e)) es optimal (by simpa [vote, flat] using counts) (by simp [vote])
  intro e he
  have h := List.map_inj_left.mp equality e he
  exact congrArg (fun c => c.plus.headD e.1) h

/-- A replacement between the strict lower and upper probes gives
the same answer to every actual probe, in either orientation. -/
theorem replay (x y : Nat) (asked : Nat → Prop)
    (lower : ∀ z, asked z → z < x → z < y)
    (upper : ∀ z, asked z → x < z → y < z)
    (z : Nat) (hz : asked z) (distinct : z ≠ x) :
    (z < x ↔ z < y) ∧ (x < z ↔ y < z) := by
  have := lower z hz
  have := upper z hz
  omega

end LinearMatroid.ProbeDictionary
