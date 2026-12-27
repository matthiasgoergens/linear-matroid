import LinearMatroid.OrderRepair

/-! Stability of disagreement between two matroids under a common
change of order. Exceptional labels are proof data only. -/
namespace LinearMatroid.ProxyDistance
open InversionMatch OrderRepair Classical
noncomputable section
variable {α : Type} {M N : Rank α} {p q : Order α} {x y z : α}

def gap (M N : Rank α) (p : Order α) (x : α) := win M p x ∧ ¬ win N p x

/-- Each newly missed winner can use a reversal in one of the two
matroids. Exclude old misses on the partner side to avoid collisions. -/
def route (M N : Rank α) (p q : Order α) (x y : α) :=
  paired M p q x y ∨ paired N q p x y

theorem existsRoute (a : gap M N p x) (b : ¬gap M N q x) :
    ∃ y, route M N p q x y := by
  by_cases h : win M q x
  · obtain ⟨y,e,_⟩ := matching (show win N q x from by
      exact byContradiction fun l => b ⟨h,l⟩) a.2
    exact ⟨y,.inr e⟩
  · obtain ⟨y,e,_⟩ := matching a.1 h
    exact ⟨y,.inl e⟩

theorem opposite (r : route M N p q x y) : ¬gap M N p y := by
  rcases r with h|h
  · exact fun a => h.2.1.2 a.1
  · exact fun a => a.2 h.2.1.1

theorem collision (r : route M N p q x y) (s : route M N p q z y)
    (fresh : ¬gap M N q y) : x = z := by
  rcases r with a|a <;> rcases s with b|b
  · exact endpoint (reversePair a).2.2 (reversePair b).2.2 a.1.2 b.1.2
  · exact (fresh ⟨a.2.1.1,b.2.1.2⟩).elim
  · exact (fresh ⟨b.2.1.1,a.2.1.2⟩).elim
  · exact endpoint (reversePair a).2.2 (reversePair b).2.2 a.1.2 b.1.2

/-- A cover of the inversions pays once, even though both matroids
are being evaluated in the new order. -/
theorem stability (M N : Rank α) (p q : Order α) (H : Mask α)
    (same : ∀ x y, ¬H x → ¬H y → p.pos x < p.pos y → q.pos x < q.pos y)
    (xs : List α) (nd : xs.Nodup) (full : ∀ x, x ∈ xs) :
    (labels xs (gap M N p)).length ≤
      (labels xs H).length + (labels xs (gap M N q)).length := by
  let L := labels xs (gap M N p)
  let D := fun x => H x ∨ gap M N q x
  have ok (x : α) (m : x ∈ L) : gap M N p x :=
    of_decide_eq_true (List.mem_filter.mp m).2
  have ex (x : α) : ∃ y, x ∈ L → ¬D x → route M N p q x y := by
    by_cases h : x ∈ L ∧ ¬D x
    · obtain ⟨y,r⟩ := existsRoute (ok x h.1) (fun a => h.2 (.inr a))
      exact ⟨y,fun _ _ => r⟩
    exact ⟨x,fun a b => (h ⟨a,b⟩).elim⟩
  let f := fun x => choose (ex x)
  have via (x : α) (m : x ∈ L) (n : ¬D x) : route M N p q x (f x) :=
    choose_spec (ex x) m n
  let dest := (labels xs H).map (fun x => (false,x)) ++
              (labels xs (gap M N q)).map (fun x => (true,x))
  let g := fun x => if D x then (decide (gap M N q x),x)
    else (decide (paired N q p x (f x) ∧ gap M N q (f x)),f x)
  have sub : L.map g ⊆ dest := by
    intro y h
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
    by_cases d : D x
    · by_cases old : gap M N q x
      · simp [dest,g,d,old,labels,full]
      · have hx := d.resolve_right old
        simp [dest,g,d,old,labels,full,hx]
    have b : ¬H x := fun c => d (.inl c)
    have h : H (f x) := by
      apply byContradiction
      intro a
      rcases via x m d with r|r
      · exact Nat.lt_asymm (same _ _ b a (inversion r).1) (inversion r).2
      · exact Nat.lt_asymm (same _ _ a b (inversion r).2) (inversion r).1
    by_cases t : paired N q p x (f x) ∧ gap M N q (f x)
    · simp [dest,g,d,t,labels,full]
    · simp [dest,g,d,t,labels,full,h]
      exact fun a b => t ⟨a,b⟩
  have nod : (L.map g).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ (show L.Nodup from List.Pairwise.filter _ nd)
    intro x y mx my ne eq
    unfold g at eq
    split at eq <;> split at eq
    · exact ne (congrArg Prod.snd eq)
    · have e : x = f y := congrArg Prod.snd eq
      exact opposite (via y my ‹¬D y›) (e ▸ ok x mx)
    · have e : f x = y := congrArg Prod.snd eq
      exact opposite (via x mx ‹¬D x›) (e.symm ▸ ok y my)
    · rename_i a b
      have e : f x = f y := congrArg Prod.snd eq
      have h := via y my b
      rw [← e] at h eq
      by_cases old : gap M N q (f x)
      · simp [old] at eq
        by_cases t : paired N q p x (f x)
        · have u := eq.mp t
          exact ne (endpoint (reversePair t).2.2 (reversePair u).2.2 t.1.2 u.1.2)
        · have r := (via x mx a).resolve_right t
          have s := h.resolve_right (mt eq.mpr t)
          exact ne (endpoint (reversePair r).2.2 (reversePair s).2.2 r.1.2 s.1.2)
      · exact ne (collision (via x mx a) h old)
  simpa only [dest,List.length_append,List.length_map] using nod.length_le_of_subset sub

end
end LinearMatroid.ProxyDistance
