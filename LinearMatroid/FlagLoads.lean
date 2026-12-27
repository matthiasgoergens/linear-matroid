import LinearMatroid.LoserCover

/-! A hidden partition by activation time bounds the scan depth of a
public chain of flats. All ranks and counts refer to the same ground. -/
namespace LinearMatroid.FlagLoads
open Classical LocalOrder LayoutSlack
noncomputable section
variable {α : Type}

def union (A B : Mask α) : Mask α := fun x => A x ∨ B x
def meet (A B : Mask α) : Mask α := fun x => A x ∧ B x
def hit (X B : Mask α) := ∃ x, X x ∧ B x

/-- Every member of the new group raises rank over all earlier groups. -/
inductive Layers (M : Rank α) : Mask α → List (Mask α) → Prop
  | nil (A) : Layers M A []
  | step {A B bs} (fresh : ∀ x, B x → M.r A < M.r (add x A))
      (tail : Layers M (union A B) bs) : Layers M A (B::bs)

theorem touched (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    {A : Mask α} {bs : List (Mask α)} (ok : Layers M A bs) (X : Mask α) :
    M.r (meet X A) + (bs.filter (fun B => decide (hit X B))).length ≤ M.r X := by
  induction ok with
  | nil A =>
    simpa using LaminarScreen.rankMono M xs full (U := meet X A) (V := X) (fun _ => And.left)
  | @step A B bs fresh _ ih =>
    have sub : Sub (meet X A) (meet X (union A B)) :=
      fun _ h => ⟨h.1, Or.inl h.2⟩
    by_cases e : hit X B
    · obtain ⟨x,hx,hb⟩ := e
      have a := Rank.smaller (A := meet X A) (fun _ => And.right) (fresh x hb)
      have b := LaminarScreen.rankMono M xs full (U := add x (meet X A))
        (V := meet X (union A B)) (by
          rintro y (rfl|h)
          · exact ⟨hx, Or.inr hb⟩
          · exact sub y h)
      have yes : hit X B := ⟨x,hx,hb⟩
      simp [yes]
      omega
    · have := LaminarScreen.rankMono M xs full sub
      simp [e]
      omega

def losses (M : Rank α) (xs : List α) (X : Mask α) :=
  tally (fun x t => X x ∧ ¬ pick M (fun _ => False) allItems x t) xs

theorem split (M : Rank α) (xs : List α) (X : Mask α) :
    inside M xs (fun _ => False) X allItems + losses M xs X = sizeOfMask X xs := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    simp only [losses,inside,sizeOfMask,tally] at *
    grind

theorem charge (M : Rank α) (xs : List α) (X : Mask α) (bs : List (Mask α))
    (cover : ∀ x, X x → ∃ B ∈ bs, B x) :
    losses M xs X ≤ ((bs.filter (fun B => decide (hit X B))).map (losses M xs)).sum := by
  have aux (cs : List (Mask α)) (Y : Mask α)
      (h : ∀ x, Y x → ∃ B ∈ cs, B x) :
      losses M xs Y ≤ (cs.map (losses M xs)).sum := by
    induction cs generalizing Y with
    | nil =>
      have eq : Y = fun _ => False := by funext x; apply propext; simpa using h x
      rw [eq]
      clear h
      induction xs with
      | nil => exact Nat.le_refl _
      | cons x t ih => simpa [losses,tally] using ih
    | cons B cs ih =>
      let Z : Mask α := fun x => Y x ∧ ¬ B x
      have rem : ∀ x, Z x → ∃ C ∈ cs, C x := by
        intro x hx
        obtain ⟨C,hc,hx'⟩ := h x hx.1
        rcases List.mem_cons.mp hc with rfl|hc
        · exact (hx.2 hx').elim
        exact ⟨C,hc,hx'⟩
      have a (ys : List α) : losses M ys Y ≤ losses M ys B + losses M ys Z := by
        induction ys with
        | nil => exact Nat.le_refl _
        | cons x t ht =>
          simp only [losses,tally,Z] at *
          grind
      simp only [List.map_cons,List.sum_cons]
      exact Nat.le_trans (a xs) (Nat.add_le_add_left (ih Z rem) _)
  apply aux
  intro x hx
  obtain ⟨B,hb,h⟩ := cover x hx
  exact ⟨B, List.mem_filter.mpr ⟨hb, decide_eq_true (show hit X B from ⟨x,hx,h⟩)⟩,h⟩

/-- For any public prefix X, bill the extra loser capacity of the
heaviest touched groups above the actual nullity of X. -/
theorem depth (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (X : Mask α) (bs : List (Mask α)) (ok : Layers M (fun _ => False) bs)
    (cover : ∀ x, X x → ∃ B ∈ bs, B x) (k : Nat)
    (budget : ∀ cs : List (Mask α), cs.Sublist bs → cs.length ≤ M.r X →
      M.r X + (cs.map (losses M xs)).sum ≤ sizeOfMask X xs + k) :
    deficit M xs (fun _ => False) X allItems ≤ k := by
  have t := touched M xs full ok X
  have h := budget _ List.filter_sublist (Nat.le_trans (Nat.le_add_left _ _) t)
  have := charge M xs X bs cover
  have := split M xs X
  unfold deficit
  omega

/-- A public flag is within c of the largest flat at this rank.
The prefix of a hidden flag witnesses a lower bound on that largest
size. Its disorder h controls all sublists of losing loads. -/
theorem transfer (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (X Y : Mask α) (bs : List (Mask α)) (ok : Layers M (fun _ => False) bs)
    (cover : ∀ x, X x → ∃ B ∈ bs, B x) (c h : Nat)
    (near : sizeOfMask Y xs ≤ sizeOfMask X xs + c)
    (disorder : ∀ cs : List (Mask α), cs.Sublist bs → cs.length ≤ M.r X →
      M.r X + (cs.map (losses M xs)).sum ≤ sizeOfMask Y xs + h) :
    deficit M xs (fun _ => False) X allItems ≤ c + h := by
  apply depth M xs full X bs ok cover
  intro cs sub le
  have := disorder cs sub le
  omega

theorem between (M : Rank α) (xs : List α) {X Y : Mask α}
    (sub : Sub X Y) (step : M.r Y ≤ M.r X + 1) :
    deficit M xs (fun _ => False) Y allItems ≤
      deficit M xs (fun _ => False) X allItems + 1 := by
  have mono : inside M xs (fun _ => False) X allItems ≤
      inside M xs (fun _ => False) Y allItems := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have := sub x
      simp only [inside,tally] at *
      grind
  unfold deficit
  omega

end
end LinearMatroid.FlagLoads
