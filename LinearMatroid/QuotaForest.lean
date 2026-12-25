import LinearMatroid.QuotaSchedule

/-! Slot eligibility for a forest of release times. -/
namespace LinearMatroid.QuotaForest
variable {α σ ι : Type}

structure Slots (ι : Type) where
  up : ι → ι → Prop
  refl : ∀ i, up i i
  trans : ∀ {i j k}, up i j → up j k → up i k
  fork : ∀ {i j k}, up i j → up i k → up j k ∨ up k j

variable (T : Slots ι) (job : σ → α) (release : σ → ι) (U : Mask σ)

def cut (i : ι) : Mask α :=
  fun x => ∃ z, U z ∧ job z = x ∧ T.up (release z) i

theorem nested {i j : ι} (le : T.up i j) :
    Sub (cut T job release U i) (cut T job release U j) := by
  rintro x ⟨z,h,e,a⟩
  exact ⟨z,h,e,T.trans a le⟩

theorem comparable (same : ∀ z w, job z = job w →
    T.up (release z) (release w) ∨ T.up (release w) (release z))
    {i j : ι} {x : α} (a : cut T job release U i x)
    (b : cut T job release U j x) : T.up i j ∨ T.up j i := by
  obtain ⟨z,_,e,iz⟩ := a
  obtain ⟨w,_,f,jw⟩ := b
  rcases same z w (e.trans f.symm) with h|h
  · exact T.fork iz (T.trans h jw)
  · exact T.fork (T.trans h iz) jw

theorem laminar (same : ∀ z w, job z = job w →
    T.up (release z) (release w) ∨ T.up (release w) (release z))
    (i j : ι) :
    Sub (cut T job release U i) (cut T job release U j) ∨
    Sub (cut T job release U j) (cut T job release U i) ∨
    (∀ x, cut T job release U i x → ¬cut T job release U j x) := by
  by_cases h : T.up i j
  · exact Or.inl (nested T job release U h)
  by_cases g : T.up j i
  · exact Or.inr (Or.inl (nested T job release U g))
  exact Or.inr (Or.inr (fun _ a b =>
    (comparable T job release U same a b).elim h g))

theorem paid (z : σ) (out : ¬cut T job release U (release z) (job z)) : ¬U z :=
  fun u => out ⟨z,u,rfl,T.refl _⟩

/-- A row can pay for several disjoint pieces, plus labels not
covered by the cuts. -/
theorem rowBound {cap misses covered outside actual : Nat}
    (limited : covered ≤ cap) (free : outside ≤ misses)
    (partition : actual = covered+outside) : actual ≤ cap+misses := by omega

end LinearMatroid.QuotaForest
