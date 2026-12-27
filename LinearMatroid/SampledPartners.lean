import LinearMatroid.ManyPartners

/-! Count a projected winner with no sampled old neighbour against
a mistake or a new edge. Lists run expensive first. -/
namespace LinearMatroid.SampledPartners
open Classical LocalOrder ManyPartners
noncomputable section
variable {α : Type}

def avoids (old : α → α → Prop) (T : Mask α) (v : α) :=
  ∀ u, T u → ¬ old u v

def fresh (old edge : α → α → Prop) (v : α) :=
  ∃ u, edge u v ∧ ¬ old u v

/-- T is the full sample. B is its sampled right side. D contracts
all exceptional winners in addition to C. -/
theorem round (M : Rank α) (A B C D T : Mask α)
    (bt : Sub B T) (cd : Sub C D) (dt : Sub D T)
    (xs : List α) (full : ∀ x, x ∈ xs)
    (old edge : α → α → Prop) (support : α → Mask α)
    (keep : ∀ x t, (∃ l, xs = l ++ x::t) → takeItem M T x t → ¬ D x → B x)
    (ins : ∀ x, Sub (support x) T)
    (loc : ∀ x u, support x u → ¬ D u → A u)
    (span : ∀ x, B x → ¬ D x → M.r (add x (support x)) ≤ M.r (support x))
    (propose : ∀ x t, (∃ l, xs = l ++ x::t) → B x → ¬ D x →
      ∀ u, support x u → A u → ¬ D u → u ∉ t → edge u x) :
    tally (fun x t => pick M C B x t ∧ avoids old T x) xs ≤
      sizeOfMask (fun x => D x ∧ ¬ C x) xs + sizeOfMask (fresh old edge) xs := by
  have step (x : α) (t : List α) (e : ∃ l, xs = l ++ x::t)
      (h : pick M D T x t) :=
    projected M A B C D T bt cd x t (keep x t e) (support x)
      (ins x) (loc x) (span x) h
  have loss := lost M B C D T bt (fun x h => dt x (cd x h)) cd dt xs full
    (fun x t e h => (step x t e h).1)
  have bound (ys : List α) (tail : ∃ l, xs = l ++ ys) :
      tally (fun x t => pick M C B x t ∧ avoids old T x) ys ≤
      tally (fun x t => pick M C B x t ∧ ¬ pick M D T x t) ys +
      sizeOfMask (fresh old edge) ys := by
    induction ys with
    | nil => simp [tally,sizeOfMask]
    | cons x t ih =>
      have next : pick M D T x t → avoids old T x → fresh old edge x := by
        intro h f
        obtain ⟨p,u,s,a,d,m⟩ := step x t tail h
        exact ⟨u,propose x t tail p.1 (outside M D T x t h).1 u s a d m,
          f u (ins x u s)⟩
      obtain ⟨l,e⟩ := tail
      have prev := ih ⟨l++[x],by simp [e]⟩
      simp only [sizeOfMask,tally] at prev ⊢
      grind
  have := bound xs ⟨[],rfl⟩
  omega

theorem degree (boundary rest degree t : Nat)
    (minimal : boundary + (rest + degree) ≤ boundary + t + rest) :
    degree ≤ t := by omega

end
end LinearMatroid.SampledPartners

namespace LinearMatroid.SampledPartners

/-- Means per draw. h is 2^t, noise includes the tolerance in the
avoidance estimate plus the amortised number of new edges. -/
theorem cut (a b x y m f g h noise imbalance witnesses avoiding : Rat)
    (pos : 0 ≤ h)
    (before : b-(x-a) ≤ 2*witnesses+2*m+imbalance)
    (sample : witnesses ≤ h*(avoiding+noise))
    (budget : avoiding ≤ f+g) :
    y ≤ (x-a)+(y-b)+2*m+imbalance+2*h*(f+g+noise) := by
  have := Rat.mul_nonneg pos (show 0 ≤ f+g-avoiding by grind)
  grind

/-- A covering label pays only when the proposal differs from the
hidden mark. Averaging under nearly fair posterior bits doubles the
required size of a cover. -/
theorem cover (y err bias cost hits : Rat)
    (cap : y ≤ hits + err) (fair : 2*hits ≤ cost + 2*bias) :
    2*y ≤ cost + 2*(bias+err) := by grind

end LinearMatroid.SampledPartners

namespace LinearMatroid.SampledPartners

/-- The output toggles precisely the labels in the cover. -/
structure Bit where
  guess : Bool
  mark : Bool
  covered : Bool

def misses (b : Bit) := ((b.guess ^^ b.covered) != b.mark).toNat
def hits (b : Bit) := (b.covered && (b.guess != b.mark)).toNat
def added (b : Bit) := (!b.guess && b.mark).toNat

theorem toggle (xs : List Bit) :
    (xs.map misses).sum + (xs.map (fun b => b.mark.toNat)).sum +
      2 * (xs.map hits).sum =
    (xs.map (fun b => b.covered.toNat)).sum +
      (xs.map (fun b => b.guess.toNat)).sum + 2 * (xs.map added).sum := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    have h : misses b + b.mark.toNat + 2 * hits b =
        b.covered.toNat + b.guess.toNat + 2 * added b := by
      obtain ⟨a,c,d⟩ := b
      cases a <;> cases c <;> cases d <;> decide
    simp only [List.map_cons,List.sum_cons]
    omega

theorem predict (xs : List Bit) (loss : Nat)
    (bound : (xs.map added).sum ≤ (xs.map hits).sum + loss) :
    (xs.map misses).sum + (xs.map (fun b => b.mark.toNat)).sum ≤
      (xs.map (fun b => b.covered.toNat)).sum +
      (xs.map (fun b => b.guess.toNat)).sum + 2 * loss := by
  have := toggle xs
  omega

end LinearMatroid.SampledPartners
