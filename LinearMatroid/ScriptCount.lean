import LinearMatroid.PrefixClasses
import LinearMatroid.SplitBound

namespace LinearMatroid.Runnable
open PrefixClasses ForestCount ClientIndex
variable {n H : Nat} {graph : (Fin n → Bool) → Edges n} {α : Type}

/-- One common labelling indexes the words for every possible path. -/
def Realizes (index : Nat → Option (Fin n)) (a : Input graph H) (s : Script) :=
  ∀ x d b, ((x,d),b) ∈ s → ∃ i, index x = some i ∧ a.asked d i ∧ (a.W i)[d]? = some b

private theorem path_unique {index : Nat → Option (Fin n)} {a b : Input graph H}
    (same : ∀ d x, a.asked d x → (a.W x)[d]? = (b.W x)[d]?)
    (p : Prog α) (u v : Script) (hu : u ∈ scripts p) (hv : v ∈ scripts p)
    (au : Realizes index a u) (bv : Realizes index b v) : u = v := by
  induction p generalizing u v with
  | ret => simp [scripts] at hu hv; exact hu.trans hv.symm
  | ask x d k ih =>
    obtain ⟨c, s, hs, rfl⟩ := (mem_ask _ _ _ _).mp hu
    obtain ⟨e, t, ht, rfl⟩ := (mem_ask _ _ _ _).mp hv
    obtain ⟨i, hi, q, left⟩ := au x d c (by simp)
    obtain ⟨j, hj, _, right⟩ := bv x d e (by simp)
    have ij := Option.some.inj (hi.symm.trans hj)
    subst j
    have ce := Option.some.inj (left.symm.trans ((same d i q).trans right))
    subst e
    exact congrArg (_ :: ·) (ih c s t hs ht
      (fun y l z h => au y l z (List.mem_cons_of_mem _ h))
      (fun y l z h => bv y l z (List.mem_cons_of_mem _ h)))

theorem scripts_count (p : Prog α) (index : Nat → Option (Fin n))
    (model : ∀ s ∈ scripts p, ∃ a : Input graph H, Realizes index a s)
    {w : Nat} (large : H < 2^w) : (scripts p).length ≤ 2^(5*n+n*w) := by
  let ts := (scripts p).attach
  have nd : ts.Nodup := by
    have mapped : (ts.map (fun s => s.val.map Prod.snd)).Nodup := by
      rw [show (fun s : {x // x ∈ scripts p} => s.val.map Prod.snd) =
        (List.map Prod.snd) ∘ Subtype.val from rfl, ← List.map_map]
      simpa [ts] using scripts_nodup p
    exact List.Pairwise.imp (fun {x y} h eq => h (by rw [eq])) (List.pairwise_map.mp mapped)
  let input := fun s : {x // x ∈ scripts p} => Classical.choose (model s.val s.property)
  have result := PrefixClasses.count ts nd input (fun u v same =>
    Subtype.ext (path_unique same p u.val v.val u.property v.property
      (Classical.choose_spec (model u.val u.property))
      (Classical.choose_spec (model v.val v.property)))) large
  simpa [ts] using result

/-- Comparison cost of the executable request loop from a structural
hypothesis on its paths, without a numerical script-count assumption. -/
theorem split_play_from_components (w : Nat → Nat) (lt : Nat → Nat → Bool)
    (ord : ∀ x y, lt x y = decide (w x < w y)) (anchors : List Nat)
    (sorted : anchors.Pairwise (fun a b => w a ≤ w b))
    (r : List Nat → Nat) (E : List Nat) (f : Forced) (nd : E.Nodup)
    (index : Nat → Option (Fin n))
    (model : ∀ s ∈ scripts (tree r E f (heightOf anchors.length)),
      ∃ a : Input graph (heightOf anchors.length), Realizes index a s)
    {k : Nat} (large : heightOf anchors.length < 2^k) :
    2 * (((play (simAsk (candidates r E f (heightOf anchors.length)) anchors
              (heightOf anchors.length) f)
            (tree r E f (heightOf anchors.length))).run ⟨initial E f, 0⟩).cost lt)
      ≤ 15 * (5*n+n*k + E.length) + 24 :=
  split_play_sorted w lt ord anchors sorted r E f nd _ (scripts_count _ index model large)

end LinearMatroid.Runnable
