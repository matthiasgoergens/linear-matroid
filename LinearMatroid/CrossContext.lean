import LinearMatroid.FreeRows

/-! Charging errors in a block to a cut with one block toggled. -/
namespace LinearMatroid.CrossContext
open Classical LocalOrder Freeze Repair
noncomputable section
variable {α : Type}

/-- C is contracted on both cuts. I are the newly released rows.
D are surviving winners from the old active set, excluding winners
inside the block. U are still available external competitors.
The intermediate restriction keeps D, I and U. -/
theorem charge (M : Rank α) (xs : List α) (C I D U Z old top : Mask α)
    (dis : ∀ x, (D x → ¬I x ∧ ¬U x) ∧ (U x → ¬I x))
    (oldInc : Sub (join D U) old)
    (topInc : Sub (join I (join D U)) top)
    (survive : ∀ x t, (∃ l, xs = l ++ x::t) → D x →
      pick M (join C I) old x t)
    (room : tally (pick M C (join I (join D U))) xs ≤
      sizeOfMask D xs + sizeOfMask I xs + sizeOfMask Z xs) :
    tally (fun x t => U x ∧ pick M (join C (join D Z)) (join I U) x t) xs ≤
      tally (fun x t => I x ∧ ¬pick M C top x t) xs + sizeOfMask Z xs := by
  let mid := pick M C (join I (join D U))
  have aux (ys : List α) (tail : ∃ l, xs = l ++ ys) :
      tally (fun x t => U x ∧ pick M (join C (join D Z)) (join I U) x t) ys +
      sizeOfMask D ys + sizeOfMask I ys ≤ tally mid ys +
      tally (fun x t => I x ∧ ¬pick M C top x t) ys := by
    induction ys with
    | nil => simp [sizeOfMask,tally]
    | cons x t ih =>
      obtain ⟨l,e⟩ := tail
      have rest := ih ⟨l ++ [x],by simp [e]⟩
      have d (a : D x) : mid x t := by
        refine ⟨Or.inr (Or.inl a),Rank.smaller ?_ (survive x t ⟨l,e⟩ a).2⟩
        intro y h
        rcases h with c | ⟨m,i|v⟩
        · exact Or.inl (Or.inl c)
        · exact Or.inl (Or.inr i)
        · exact Or.inr ⟨m,oldInc _ v⟩
      have u (a : U x) (b : pick M (join C (join D Z)) (join I U) x t) : mid x t := by
        refine ⟨Or.inr (Or.inr a),Rank.smaller ?_ b.2⟩
        intro y h
        rcases h with c | ⟨m,i|d|v⟩
        · exact Or.inl (Or.inl c)
        · exact Or.inr ⟨m,Or.inl i⟩
        · exact Or.inl (Or.inr (Or.inl d))
        · exact Or.inr ⟨m,Or.inr v⟩
      have i (a : I x) (b : pick M C top x t) : mid x t := by
        refine ⟨Or.inl a,Rank.smaller ?_ b.2⟩
        exact fun y h => h.imp_right (fun w => ⟨w.1,topInc y w.2⟩)
      have := dis x
      simp only [sizeOfMask,tally] at rest ⊢
      grind
  have h := aux xs ⟨[],rfl⟩
  unfold mid at h
  omega

/-- Local winners lost when lifting are paid for by outside
winners in the test with the local outsiders omitted. -/
theorem leakage (M : Rank α) (xs : List α) (C I L U : Mask α)
    (row : Sub I L)
    (size : tally (pick M C L) xs = tally (pick M C (join L U)) xs) :
    tally (fun x t => pick M C L x t ∧ ¬pick M C (join L U) x t) xs ≤
      tally (fun x t => U x ∧ pick M C (join I U) x t) xs := by
  suffices ∀ ys,
      tally (fun x t => pick M C L x t ∧ ¬pick M C (join L U) x t) ys +
      tally (pick M C (join L U)) ys ≤
      tally (fun x t => U x ∧ pick M C (join I U) x t) ys +
      tally (pick M C L) ys by have := this xs; omega
  intro ys
  induction ys with
  | nil => simp [tally]
  | cons x t ih =>
    have alt (b : pick M C (join L U) x t) :
        pick M C L x t ∨ (U x ∧ pick M C (join I U) x t) := by
      rcases b.1 with l|u
      · left
        refine ⟨l,Rank.smaller ?_ b.2⟩
        exact fun _ h => h.imp_right (fun w => ⟨w.1,Or.inl w.2⟩)
      · right
        refine ⟨u,Or.inr u,Rank.smaller ?_ b.2⟩
        exact fun _ h => h.imp_right (fun w => ⟨w.1,w.2.imp_left (row _)⟩)
    simp only [tally]
    grind

/-- Releasing contractions and retaining the same playing field
preserves every previously free winner. A newly active label may
also come from the old contracted set. -/
theorem lift (M : Rank α) (C A D T : Mask α)
    (contract : Sub D C) (poolSub : Sub T (join C A))
    (x : α) (t : List α) (mem : T x) (p : pick M C A x t) :
    pick M D T x t := by
  refine ⟨mem,Rank.smaller ?_ p.2⟩
  intro y h
  rcases h with d|⟨m,u⟩
  · exact Or.inl (contract y d)
  rcases poolSub y u with c|a
  · exact Or.inl c
  · exact Or.inr ⟨m,a⟩

/-- J contains the ordinary side answer H and all but z predictions.
Its extra capacity k charges predictions that can displace H. -/
theorem overlap (xs : List α) (J H P : Mask α) (k z : Nat)
    (inc : Sub H J) (room : sizeOfMask J xs ≤ sizeOfMask H xs + k)
    (lost : sizeOfMask (fun x => P x ∧ ¬J x) xs ≤ z) :
    sizeOfMask (fun x => P x ∧ ¬H x) xs ≤ k+z := by
  suffices ∀ ys,
      sizeOfMask (fun x => P x ∧ ¬H x) ys + sizeOfMask H ys ≤
      sizeOfMask J ys + sizeOfMask (fun x => P x ∧ ¬J x) ys by
    have := this xs
    omega
  intro ys
  induction ys with
  | nil => simp [sizeOfMask,tally]
  | cons x t ih =>
    have := inc x
    simp only [sizeOfMask,tally] at ih ⊢
    grind

variable {ι : Type}

def bill (is : List ι) (f : ι → Mask ι → Nat) (S : Mask ι) :=
  (is.map fun i => if S i then f i S else 0).sum

def toggled (is : List ι) (f : ι → Mask ι → Nat) (S : Mask ι) :=
  (is.map fun i => if S i then 0 else f i (add i S)).sum

theorem average (is : List ι) (nd : is.Nodup) (f : ι → Mask ι → Nat) :
    massD 1 is (fun S => toggled is f S) = massD 1 is (fun S => bill is f S) := by
  suffices ∀ js : List ι, js ⊆ is →
      massD 1 is (fun S => toggled js f S) = massD 1 is (fun S => bill js f S) from this is (fun _ h => h)
  intro js
  induction js with
  | nil => intro; rfl
  | cons i t ih =>
    intro sub
    have h := FreeRows.toggle 1 is nd i (sub (by simp)) (f i)
    have rest := ih (fun x hx => sub (by simp [hx]))
    simp only [toggled,bill,List.map_cons,List.sum_cons,plus,Nat.one_mul] at *
    omega

theorem side (miss k other z flipped : Nat)
    (leak : z ≤ k + flipped) (err : miss ≤ other + k + z) :
    miss ≤ other + 2*k + flipped := by omega

/-- Clear denominator 48 in the bounds for context repair and
prediction repair. All masses may be scaled by a common denominator. -/
theorem budget (n k miss contexts finalCost : Nat)
    (small : 4096*k ≤ n) (prediction : miss ≤ 8*k)
    (first : 8*contexts ≤ n + 1024*k)
    (second : 48*finalCost ≤ 37*n + 912*miss) :
    32*(contexts + finalCost) ≤ 31*n := by omega

end
end LinearMatroid.CrossContext
