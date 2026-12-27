import LinearMatroid.LocalGuard

/-! Delayed rows in a hierarchy of release queries. -/
namespace LinearMatroid.RowDelay
open Classical LocalOrder AnchorFilter
noncomputable section
variable {α : Type}

def free (U Z : Mask α) : Mask α := fun x => U x ∧ ¬ Z x

/-- Decreasing suspensions preserve all earlier gains. -/
theorem extend (M : Rank α) (D U V Z W T : Mask α)
    (up : Sub U V) (down : Sub W Z) (disj : ∀ y, T y → ¬ D y)
    (x : α) (t : List α)
    (win : query M D (free U Z) T x t) :
    query M D (free V W) T x t := by
  have larger : Sub (free U Z) (free V W) :=
    fun y h => ⟨up y h.1, fun w => h.2 (down y w)⟩
  exact promote M D _ _ T T larger (fun _ h => h) x t
    (Or.imp_left And.left win.1) disj win

/-- Every external winner is on the key side of the cover. The cover
is required only at support rows that are not cheaper than x. -/
theorem listed (M : Rank α) (D U Z T C K : Mask α) (x : α) (t : List α)
    (span : M.r (add x C) ≤ M.r C) (rows : Sub C D)
    (cover : ∀ b, C b → U b → b ∉ t → Z b ∨ K x)
    (win : query M D (free U Z) T x t) : K x := by
  apply Classical.byContradiction; intro k
  apply LocalGuard.outside M D (free U Z) T C x t span rows _ win
  intro b c u
  exact Classical.byContradiction fun h => u.2 ((cover b c u.1 h).resolve_right k)

/-- Count internal gains lost to suspension on a list of labels. -/
theorem inside (A B U : Mask α) (sub : Sub A B) (xs : List α) :
    sizeOfMask (fun x => B x ∧ U x) xs + sizeOfMask A xs ≤
    sizeOfMask (fun x => A x ∧ U x) xs + sizeOfMask B xs := by
  unfold sizeOfMask
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    have h := sub x
    simp only [tally]
    by_cases a : A x <;> by_cases b : B x <;> by_cases u : U x <;> simp [a,b,u] at * <;> omega

/-- Suppressing z rows loses at most z internal certificates. -/
theorem loss (A B U : Mask α) (sub : Sub A B) (xs : List α) (z : Nat)
    (gap : sizeOfMask A xs + z = sizeOfMask B xs) :
    sizeOfMask (fun x => B x ∧ U x) xs ≤
    sizeOfMask (fun x => A x ∧ U x) xs + z := by
  have := inside A B U sub xs
  omega

/-- A single charge vector covers all thresholds, with suspensions
automatically nested. Twice the vertex charge is the cutoff. -/
theorem schedule (p : α → Nat) (a b : α) (j k : Nat)
    (later : j ≤ k) (edge : k ≤ p a + p b) :
    (k ≤ 2*p a → j ≤ 2*p a) ∧ (j ≤ 2*p a ∨ j ≤ 2*p b) := by omega

/-- Doubling prices make covering even a long run affordable. -/
theorem amortise (prices : List Nat) (p : Nat)
    (double : prices.Pairwise (fun a b => 2*a ≤ b))
    (small : ∀ a ∈ prices, a ≤ 2*p) :
    prices.sum ≤ 4*p := by
  suffices ∀ l : List Nat, l.Pairwise (fun a b => 2*a ≤ b) →
      ∀ cap : Nat, (∀ a ∈ l, a ≤ cap) → l.sum ≤ 2*cap by
    have := this prices double (2*p) small
    omega
  intro l
  rw [← List.reverse_reverse l]
  generalize l.reverse = r
  induction r with
  | nil => simp
  | cons a l ih =>
    rw [List.reverse_cons]
    intro h cap lim
    rw [List.pairwise_append] at h
    have last := lim a (by simp)
    have := ih h.1 (a/2) (fun x hx => by
      have := h.2.2 x hx a (by simp)
      omega)
    simp only [List.sum_append,List.sum_singleton]
    omega

end
end LinearMatroid.RowDelay
