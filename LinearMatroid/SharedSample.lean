import LinearMatroid.LocalList

/-! Two deterministic steps behind the binomial lower bound for the
penalty of any candidate basis inspected on a common sample. -/
namespace LinearMatroid.SharedSample
open Classical LocalOrder LocalList
noncomputable section
variable {α : Type}

def frozen (B S : Mask α) : Mask α := fun x => B x ∧ ¬ S x
def active (B S : Mask α) : Mask α := fun x => ¬ frozen B S x

def outsider (M : Rank α) (B S : Mask α) (x : α) (t : List α) :=
  ¬ B x ∧ pick M (frozen B S) (active B S) x t

/-- After contracting the unsampled insiders, each sampled losing
insider is still a loser. The projected rank is the number of sampled
insiders. Thus at least this many outsiders win in the projection. -/
theorem rows (M : Rank α) (B S : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs)
    (basis : M.r (frozen B S) + sizeOfMask (fun y => B y ∧ S y) xs =
      M.r allItems) :
    tally (fun x t => B x ∧ S x ∧ ¬ takeItem M allItems x t) xs ≤
      tally (outsider M B S) xs := by
  have h := total M (frozen B S) (active B S) xs
  have eq : pool (frozen B S) (active B S) xs = allItems := by
    funext y; simp [pool,seen,full,active,allItems,Classical.or_iff_not_imp_left]
  rw [eq] at h
  have aux (ys : List α) :
      tally (fun x t => B x ∧ S x ∧ ¬ takeItem M allItems x t) ys +
        tally (pick M (frozen B S) (active B S)) ys ≤
      tally (outsider M B S) ys + sizeOfMask (fun y => B y ∧ S y) ys := by
    induction ys with
    | nil => simp [sizeOfMask,tally]
    | cons x t ih =>
      have imp (a : pick M (frozen B S) (active B S) x t) :
          (B x → S x) ∧ takeItem M allItems x t := by
        refine ⟨fun b => Classical.byContradiction (fun s => a.1 ⟨b,s⟩),
          trivial,Rank.smaller ?_ a.2⟩
        intro y hy
        by_cases f : frozen B S y
        · exact Or.inl f
        exact Or.inr ⟨hy.1,f⟩
      unfold sizeOfMask outsider at *
      simp only [tally]
      grind
  have := aux xs
  omega

/-- Every sampled projected outsider winner survives the restriction
to the sample. The projection used only the insider coins. -/
theorem columns (M : Rank α) (B S : Mask α) (xs : List α) :
    tally (fun x t => S x ∧ outsider M B S x t) xs ≤ penalty M B S xs := by
  induction xs with
  | nil => simp [tally,penalty]
  | cons x t ih =>
    have imp (a : S x ∧ outsider M B S x t) :
        ¬ B x ∧ pick M (frozen B S) S x t := by
      refine ⟨a.2.1,a.1,Rank.smaller ?_ a.2.2.2⟩
      intro y hy
      rcases hy with f | s
      · exact Or.inl f
      exact Or.inr ⟨s.1, fun h => h.2 s.2⟩
    unfold penalty at *
    unfold frozen at imp
    simp only [tally]
    grind

theorem depends (M : Rank α) (B S T : Mask α)
    (eq : ∀ x, B x → (S x ↔ T x)) : outsider M B S = outsider M B T := by
  have h : frozen B S = frozen B T := by
    funext y; simp [frozen]; grind
  funext x t
  unfold outsider active
  rw [h]

def avg (p : Rat) : List α → (Mask α → Rat) → Rat
  | [], f => f (fun _ => False)
  | x::t, f => (1-p)*avg p t f + p*avg p t (fun S => f (add x S))

theorem monotone (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1)
    (xs : List α) (f g : Mask α → Rat) (h : ∀ S, f S ≤ g S) :
    avg p xs f ≤ avg p xs g := by
  induction xs generalizing f g with
  | nil => exact h _
  | cons x t ih =>
    rw [avg,avg]
    have a := Rat.mul_le_mul_of_nonneg_left (ih f g h) (show 0 ≤ 1-p by grind)
    have b := Rat.mul_le_mul_of_nonneg_left
      (ih (fun S => f (add x S)) (fun S => g (add x S)) (fun _ => h _)) lo
    grind

private theorem factor (p c : Rat) (xs : List α) (f : Mask α → Rat) :
    avg p xs (fun S => c * f S) = c * avg p xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x t ih =>
    rw [avg,avg,ih,ih (fun S => f (add x S))]
    grind

private theorem support (p : Rat) (xs : List α) (f g : Mask α → Rat)
    (h : ∀ S, (∀ y, S y → y ∈ xs) → f S = g S) :
    avg p xs f = avg p xs g := by
  induction xs generalizing f g with
  | nil => exact h _ (fun _ hy => False.elim hy)
  | cons x t ih =>
    rw [avg,avg,ih f g (fun S s => h S (fun y hy => by simp [s y hy]))]
    rw [ih (fun S => f (add x S)) (fun S => g (add x S)) (fun S s =>
      h _ (fun y hy => List.mem_cons.mpr (hy.imp_right (s y))))]

theorem thin (p z : Rat) (xs : List α) (nd : xs.Nodup)
    (P : α → List α → Prop) :
    avg p xs (fun S => z ^ tally (fun x t => S x ∧ P x t) xs) =
      (1-p+p*z) ^ tally P xs := by
  induction xs with
  | nil => simp [avg,tally]
  | cons x t ih =>
    obtain ⟨fresh,nt⟩ := List.nodup_cons.mp nd
    let f := fun S : Mask α => z ^ tally (fun y u => S y ∧ P y u) t
    let c : Rat := if P x t then z else 1
    rw [avg]
    have no : avg p t (fun S => z ^ tally (fun y u => S y ∧ P y u) (x::t)) =
        avg p t f := by
      apply support
      intro S s
      have n : ¬ S x := fun h => fresh (s _ h)
      simp [f,tally,n]
    have yes : avg p t (fun S => z ^ tally (fun y u => add x S y ∧ P y u) (x::t)) =
        avg p t (fun S => c*f S) := by
      apply support
      intro S _
      have eq (ys : List α) (h : x ∉ ys) :
          tally (fun y u => add x S y ∧ P y u) ys =
          tally (fun y u => S y ∧ P y u) ys := by
        induction ys with
        | nil => rfl
        | cons y ys it =>
          simp only [List.mem_cons,not_or] at h
          rw [tally,tally,it h.2]
          simp [add,Ne.symm h.1]
      rw [tally,eq t fresh]
      have a : add x S x := Or.inl rfl
      by_cases b : P x t <;> simp [a,b,c,f,Nat.add_comm 1,Rat.pow_succ,Rat.mul_comm]
    rw [no,yes,factor]
    have e : avg p t f = (1-p+p*z)^tally P t := ih nt
    rw [e,tally]
    by_cases b : P x t <;> simp [b,c,Nat.add_comm 1,Rat.pow_succ] <;> grind


private theorem decrease (z : Rat) (lo : 0 ≤ z) (hi : z ≤ 1)
    {a b : Nat} (ab : a ≤ b) : z^b ≤ z^a := by
  induction ab with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    rw [Rat.pow_succ]
    have := Rat.mul_le_mul_of_nonneg_left hi (Rat.pow_nonneg (n := n) lo)
    grind

def sample (B J K : Mask α) : Mask α := fun y => if B y then J y else K y

/-- Laplace transform bound for the sampled penalty. J and K are
independent coin masks for the insider and outsider labels. -/
theorem laplace (M : Rank α) (B : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) (nd : xs.Nodup)
    (basis : ∀ J, M.r (frozen B J) + sizeOfMask (fun y => B y ∧ J y) xs =
      M.r allItems)
    (p z : Rat) (lo : 0 ≤ p) (hi : p ≤ 1) (zl : 0 ≤ z) (zh : z ≤ 1) :
    avg p xs (fun J => avg p xs (fun K => z ^ penalty M B (sample B J K) xs)) ≤
      (1-p*p+p*p*z) ^ tally (fun x t => B x ∧ ¬ takeItem M allItems x t) xs := by
  let P := fun x t => B x ∧ ¬ takeItem M allItems x t
  let u := 1-p+p*z
  have ul : 0 ≤ u := by unfold u; have := Rat.mul_nonneg lo zl; grind
  have uh : u ≤ 1 := by unfold u; have := Rat.mul_le_mul_of_nonneg_left zh lo; grind
  rw [show 1-p*p+p*p*z = 1-p+p*u by unfold u; grind, ←thin p u xs nd P]
  apply monotone p lo hi
  intro J
  have size : tally (fun x t => J x ∧ P x t) xs ≤ tally (outsider M B J) xs := by
    simpa only [P,and_left_comm,and_assoc,and_comm] using rows M B J xs full (basis J)
  apply Rat.le_trans _ (decrease u ul uh size)
  unfold u
  rw [←thin p z xs nd (outsider M B J)]
  apply monotone p lo hi
  intro K
  apply decrease z zl zh
  have h := columns M B (sample B J K) xs
  rw [depends M B (sample B J K) J (by intro x hx; simp [sample,hx])] at h
  have eq : (fun x t => sample B J K x ∧ outsider M B J x t) =
      (fun x t => K x ∧ outsider M B J x t) := by
    funext x t
    by_cases b : B x <;> simp [sample,outsider,b]
  rw [eq] at h
  exact h

end
end LinearMatroid.SharedSample
