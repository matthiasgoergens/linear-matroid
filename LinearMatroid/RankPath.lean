import LinearMatroid.RankList

/-! Projected greedy winners and simultaneous releases of packets. -/
namespace LinearMatroid.RankPath
open Classical LocalOrder
noncomputable section
variable {α : Type}

theorem persist (M : Rank α) {D C : Mask α} (h : Sub D C)
    (A : Mask α) (x : α) (t : List α) (p : pick M C A x t) :
    pick M D A x t :=
  ⟨p.1,Rank.smaller (fun y a => Or.imp (h y) id a) p.2⟩

def fresh (M : Rank α) (A C D : Mask α) (x : α) (t : List α) :=
  pick M D A x t ∧ ¬ pick M C A x t

theorem redraw (M : Rank α) (A C : Mask α) {D C' : Mask α} (h : Sub D C')
    (x : α) (t : List α) (p : pick M C' A x t) (q : ¬ pick M C A x t) :
    fresh M A C D x t := ⟨persist M h A x t p,q⟩

theorem count (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    {C A : Mask α} (h : Sub C A) :
    M.r C + tally (pick M C A) xs = M.r A := by
  have e : pool C A xs = A := by
    funext x
    exact propext ⟨fun p => p.elim (h x) And.right,fun a => .inr ⟨full x,a⟩⟩
  rw [total,e]

theorem payout (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    {D C A : Mask α} (h : Sub D C) (k : Sub C A) :
    M.r D + tally (fresh M A C D) xs = M.r C := by
  have a := count M xs full k
  have b := count M xs full (show Sub D A from fun x p => k x (h x p))
  have c : tally (pick M C A) xs + tally (fresh M A C D) xs =
      tally (pick M D A) xs := by
    clear a b full
    induction xs with
    | nil => simp [tally]
    | cons x t ih =>
      have := persist M h A x t
      by_cases u : pick M C A x t
      · simp [tally, fresh, u, this u, Nat.add_assoc, ih]
      · by_cases v : pick M D A x t <;> simp [tally,fresh,u,v] <;> omega
  omega

/-- D lists the contractions left in the separate queries.
The missing portions of C are disjoint. -/
theorem packetSum (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    {C A : Mask α} (k : Sub C A) (ds : List (Mask α))
    (sub : ∀ D ∈ ds, Sub D C)
    (sep : ds.Pairwise (fun D E => ∀ x, C x → D x ∨ E x)) :
    (ds.map (fun D => tally (fresh M A C D) xs)).sum ≤ M.r C := by
  suffices aux : ∀ (ls : List (Mask α)) (R : Mask α), Sub R C →
      (∀ D ∈ ls, Sub D C) →
      ls.Pairwise (fun D E => ∀ x, C x → D x ∨ E x) →
      (∀ D ∈ ls, ∀ x, C x → D x ∨ R x) →
      (ls.map (fun D => tally (fresh M A C D) xs)).sum ≤ M.r R from
    aux ds C (fun _ a => a) sub sep (fun _ _ _ a => .inr a)
  intro ls
  induction ls with
  | nil => simp
  | cons D t ih =>
    intro R rc sc pw cover
    obtain ⟨hd,ht⟩ := List.pairwise_cons.mp pw
    have dc := sc D (by simp)
    have a := payout M xs full dc k
    have b := ih (fun x => R x ∧ D x) (fun x p => rc x p.1)
      (fun E m => sc E (by simp [m])) ht (by
        intro E m x c
        exact (hd E m x c).elim
          (fun d => (cover E (by simp [m]) x c).imp_right (fun r => ⟨r,d⟩)) Or.inl)
    have z := Freeze.dr M xs full
      (show Sub (fun x => R x ∧ D x) D from fun _ p => p.2) R
    have e : Freeze.join D R = C := by
      funext x
      exact propext ⟨fun p => p.elim (dc x) (rc x),cover D (by simp) x⟩
    have f : Freeze.join (fun x => R x ∧ D x) R = R := by
      funext x
      exact propext ⟨fun p => p.elim And.left id,Or.inr⟩
    rw [e,f] at z
    simp only [List.map_cons,List.sum_cons]
    omega
end
end LinearMatroid.RankPath
