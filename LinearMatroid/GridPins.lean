import LinearMatroid.PrefixPins

/-! Direct address accounting. The objective may be any scaled submodular
function. Use signed values so all differences are ordinary differences. -/
namespace LinearMatroid.GridPins
open Freeze CoreThinning PrefixPins
variable {α : Type} (f : Mask α → Int)
  (sub : ∀ X Y, f (meet X Y) + f (join X Y) ≤ f X + f Y)

include sub in
/-- D is the true prefix with the current early labels already included,
before the rest of the current bucket arrives. -/
theorem early (old now prev next : Mask α) (inc : Sub prev next) (grows : Sub old now)
    (opt : f now ≤ f (meet now (join next old))) :
    f (join next now) - f (join prev old) ≤
      f next - f (meet next (join prev old)) := by
  have a := sub now (join next old)
  have b := sub next (join prev old)
  have eq : join next (join prev old) = join next old := by
    funext x; simp only [join]; have := inc x; grind
  rw [eq] at b
  -- The old decoded set is contained in the new one.
  rw [show join now (join next old) = join next now by
    funext x; simp only [join]; have := grows x; grind] at a
  omega

include sub in
theorem stack (base : Mask α) (steps : List (Mask α × Mask α))
    (opt : ∀ z ∈ steps, ∀ B, Sub base B → f z.1 ≤ f (meet z.2 B)) :
    f (join base (unionList (steps.map Prod.snd))) - f base ≤
      (steps.map (fun z => f z.2 - f z.1)).sum := by
  induction steps with
  | nil =>
    rw [show join base (unionList (([] : List (Mask α × Mask α)).map Prod.snd)) =
      base by funext i; simp [join,unionList]]
    simp
  | cons z rest ih =>
    let B := join base (unionList (rest.map Prod.snd))
    have a := opt z (by simp) B (fun _ => Or.inl)
    have b := sub z.2 B
    have c := ih (by grind)
    rw [show join base (unionList ((z::rest).map Prod.snd)) = join z.2 B by
      funext i; simp [join,unionList,B]; grind]
    simp only [List.map_cons,List.sum_cons]
    unfold B at *
    omega

include sub in
theorem late (base next : Mask α) (steps : List (Mask α × Mask α))
    (opt : ∀ z ∈ steps, ∀ B, Sub base B → f z.1 ≤ f (meet z.2 B)) :
    let C := join base (unionList (steps.map Prod.snd))
    f (join next C) - f base ≤
      (steps.map (fun z => f z.2 - f z.1)).sum + (f next - f (meet next C)) := by
  have a := stack f sub base steps opt
  have b := sub next (join base (unionList (steps.map Prod.snd)))
  dsimp
  omega

theorem telescope (state : Nat → Int) (fee : Nat → Int) (m : Nat)
    (step : ∀ j, j < m → state (j+1) - state j ≤ fee j) :
    state m - state 0 ≤ ((List.range m).map fee).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    have a := ih (fun j h => step j (by omega))
    have b := step m (by omega)
    rw [List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega

/-- Normalised terminal charges. 'inc' sums rank increments
of the early labels in their true slices. -/
theorem terminal (earlyCount lateCount inc nu deficit beta tilt k n : Rat)
    (low : (beta+tilt)*earlyCount ≤ inc + deficit)
    (e : inc ≤ beta*earlyCount)
    (l : tilt*n ≤ k*(tilt*n) + (nu-beta*lateCount)) :
    tilt*earlyCount ≤ deficit ∧ beta*lateCount ≤ nu+(k-1)*tilt*n := by
  grind

end LinearMatroid.GridPins
