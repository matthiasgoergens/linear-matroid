import LinearMatroid.BatchSpill

/-! Squared forecast loss near the chord threshold. All aggregate
quantities below are prior means divided by the original ground size. -/
namespace LinearMatroid.PolarRepair

abbrev d : Rat := 174303/1000000
abbrev l : Rat := d/2
abbrev budget : Rat := 11554/100000
abbrev eps : Rat := 1/100000000

theorem chord (x : Rat) (lo : 0 ≤ x) (hi : x ≤ 1/2) :
    (1/2-l)*x+l/2+(1/5)*(if x ≤ (l+1/2)/2 then (if l ≤ x then x-l else l-x)
      else 1/2-x) ≤ x*(1-x)+(if l ≤ x then 0 else l-x) := by
  by_cases a : l ≤ x
  · rw [ite_eq_left a,ite_eq_left a]
    split
    · have := Rat.mul_nonneg (show 0 ≤ x-l by grind)
        (show 0 ≤ 1/2-x-1/5 by unfold l d at *; grind)
      grind
    · have := Rat.mul_nonneg (show 0 ≤ 1/2-x by grind)
        (show 0 ≤ x-l-1/5 by unfold l d at *; grind)
      grind
  · rw [ite_eq_right a,ite_eq_right a,ite_eq_left (show x ≤ (l+1/2)/2 by unfold l d at *; grind)]
    have := Rat.mul_nonneg lo (show 0 ≤ l-x by grind)
    grind

theorem root (x deficit dev core : Rat)
    (h : d ≤ x + eps) (f : 2*deficit ≤ eps)
    (sum : (1/2-l)*x + l/2 + dev/5 ≤ budget + deficit)
    (count : l*(1-core) + core/2 ≤ x + dev) (_nn : 0 ≤ dev) :
    dev ≤ 18/1000000 ∧ core ≤ 212/1000 := by
  unfold budget l eps d at *
  grind

theorem retained (mass low e shift coreShift lowShift deficit child : Rat)
    (near : e ≤ l*mass + 18/1000000)
    (limit : shift ≤ e) (parts : shift = coreShift + lowShift)
    (_available : 0 ≤ mass ∧ mass ≤ 1) (_pos : 0 ≤ deficit)
    (charge : 2*deficit + d*mass ≤ e + shift + eps)
    (ch : (1/2-l)*child+l*(1-mass)/2 ≤ budget*(1-mass)+deficit/2)
    (transfer : d - eps - (l*low + 18/1000000) ≤
        child - l*(low-mass) + deficit + coreShift) :
    lowShift ≤ 87/1000000 ∧ e - shift ≤ 37/1000000 := by
  unfold l budget eps d at *
  grind

theorem price (core kept paid err : Rat)
    (u : core ≤ 212/1000)
    (k : kept ≤ (l*(1-core)+18/1000000)/50 + 87/1000000)
    (v : paid ≤ 2*core + (1-core)/25 + 49*kept)
    (e : err ≤ 37/1000000) :
    err + (326/1000)*paid + eps < d := by
  unfold l d eps at *
  grind

theorem margins :
    let r : Rat := 253523/100000
    let α := (r+1)/(3*r)
    let β := r+1
    2*(r-1)*(174314/1000000) < r-2 ∧
    1 < (β-α)*(326/1000) ∧
    α+(β-α)*(174304/1000000) < 1 ∧
    budget + eps < (3/4-(174312/1000000)/2)*(174312/1000000) := by
  dsimp only [budget,eps]
  grind


open Classical LocalOrder Freeze Nomination Noisy SharedPadding BatchSpill
noncomputable section
variable {α : Type}

def forecast (M : Rank α) (C D : Mask α) (x : α) (t : List α) :=
  if D x ∨ rest M C D x t then pick M C (outside C) x t else takeItem M (outside D) x t

def misses (M : Rank α) (C D : Mask α) :=
  tally (fun x t => ¬(forecast M C D x t ↔ truth M x t))

theorem reconstruction (M : Rank α) (C D : Mask α) (apart : ∀ x, C x → ¬ D x)
    (xs : List α) (full : ∀ x, x ∈ xs) :
    misses M C D xs + spill M C D xs + sizeOfMask C xs + M.r allItems =
      wrong M C D xs + M.r C + M.r (outside D) := by
  have count (ys : List α) :
      misses M C D ys + spill M C D ys + sizeOfMask C ys +
      tally (pick M C (outside C)) ys = wrong M C D ys + tally (takeItem M (outside D)) ys := by
    induction ys with
    | nil => rfl
    | cons x t ih =>
      have sub (p : pick M C (outside C) x t) : truth M x t := by
        refine ⟨trivial, Rank.smaller ?_ p.2⟩
        intro y hy
        by_cases c : C y
        · exact .inl c
        exact .inr ⟨hy.1,c⟩
      have keep (p : pick M C (outside C) x t) (d : ¬D x) : rest M C D x t :=
        ⟨⟨p.1,d⟩, Rank.smaller (fun _ e => e.imp_right (fun z => ⟨z.1,z.2.1⟩)) p.2⟩
      have up (p : truth M x t) (d : ¬ D x) : takeItem M (outside D) x t :=
        restrict_take (fun _ _ => trivial) d p
      have side (p : rest M C D x t) : takeItem M (outside D) x t := by
        refine ⟨p.1.2, Rank.smaller ?_ p.2⟩
        intro y hy
        by_cases c : C y
        · exact .inl c
        exact .inr ⟨hy.1,c,hy.2⟩
      have live (p : rest M C D x t) : ¬C x ∧ ¬D x := p.1
      have off (p : pick M C (outside C) x t) : ¬C x := p.1
      have out (p : takeItem M (outside D) x t) : ¬D x := p.1
      have := apart x
      simp only [misses,forecast,spill,wrong,sizeOfMask,tally,allowed] at ih ⊢
      grind
  have a := total M C (outside C) xs
  rw [pool_full C xs full] at a
  have b := greedy_rank M (outside D) xs
  rw [show seen (outside D) xs = outside D by funext x; simp [seen,full]] at b
  have := count xs
  omega

end
end LinearMatroid.PolarRepair
