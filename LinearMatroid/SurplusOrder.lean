import LinearMatroid.SurplusTest

/-! Force the shared part of two bases in the row scan. In the
column scan omit fixed outsiders covering backward edges. -/
namespace LinearMatroid.SurplusOrder
open Classical LocalOrder MarkSpan
noncomputable section
variable {α β γ : Type} {A B R : Rank α} {K L C D U : Mask α}

def missed (A : Rank α) (K C : Mask α) :=
  tally (fun x t => C x ∧ ¬takeItem A K x t)

def delta (U : Mask α) (f g : α → List α → Prop) :=
  tally (fun x t => U x ∧ ¬(f x t ↔ g x t))

theorem triangle (U : Mask α) (f g h : α → List α → Prop) (l : List α) :
    delta U f h l ≤ delta U f g l + delta U g h l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x t ih => simp only [delta,tally] at *; grind

theorem forceBound (A : Rank α) (ck : Sub C K)
    (uc : ∀ x, U x → ¬ C x) (l : List α)
    (full : ∀ x, x ∈ l) (indep : A.r C = sizeOfMask C l) :
    delta U (pick A C K) (takeItem A K) l ≤ missed A K C l := by
  have aux (t : List α) :
      delta U (pick A C K) (takeItem A K) t + tally (pick A C K) t +
        sizeOfMask C t ≤ tally (takeItem A K) t + missed A K C t := by
    induction t with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have imp (h : pick A C K x t) : takeItem A K x t :=
        ⟨h.1,Rank.smaller (fun _ => Or.inr) h.2⟩
      have no (h : C x) : ¬pick A C K x t := by
        have eq : add x (pool C K t) = pool C K t := by
          funext y; simp only [add,pool]; grind
        intro w
        have := w.2
        rw [eq] at this
        omega
      have := uc x
      simp only [delta,tally,sizeOfMask,missed] at *
      grind
  have a := aux l
  have eq : pool C K l = seen K l := by
    funext x; have := ck x; simp only [pool,seen,full]; grind
  have b := total A C K l
  rw [eq,indep] at b
  rw [greedy_rank] at a
  omega

theorem omitBound (B : Rank α) (dl : Sub D L) (ud : Sub U D) (l : List α) :
    delta U (takeItem B L) (takeItem B D) l ≤ sizeOfMask (fun x => L x ∧ ¬D x) l := by
  have aux (t : List α) :
      delta U (takeItem B L) (takeItem B D) t + tally (takeItem B L) t ≤
      sizeOfMask (fun x => L x ∧ ¬D x) t + tally (takeItem B D) t := by
    induction t with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have := fun hx => @restrict_take α B D L x t dl hx
      have := ud x
      have : takeItem B L x t → L x := fun h => h.1
      simp only [delta,tally,sizeOfMask] at *
      grind
  have a := aux l
  have b := greedy_rank B D l
  have c := greedy_rank B L l
  have : B.r (seen D l) ≤ B.r (seen L l) := by
    have h := total B (seen D l) L l
    rw [show pool (seen D l) L l = seen L l by
      funext x; have := dl x; simp only [pool,seen]; grind] at h
    omega
  omega

theorem estimate (da : Dominates R A) (db : Dominates R B)
    (same : A.r allItems = B.r allItems)
    (ck : Sub C K) (uk : Sub U K) (uc : ∀ x, U x → ¬ C x)
    (kl : Sub K L) (dl : Sub D L) (ud : Sub U D)
    (l : List α) (full : ∀ x, x ∈ l) (indep : A.r C = sizeOfMask C l)
    (span : A.r (seen K l) = A.r allItems) :
    delta U (pick A C K) (takeItem B D) l ≤
      missed A K C l + 2 * (R.r allItems - A.r allItems) +
      SurplusTest.extra A K L l + sizeOfMask (fun x => L x ∧ ¬D x) l := by
  have a := forceBound A ck uc l full indep
  have b := omitBound B dl ud l
  have c := SurplusTest.cost da db kl (show Sub L L from fun _ => id)
    (fun _ h _ => h) l full span same
  have d (t : List α) : delta U (takeItem A K) (takeItem B L) t ≤
      SurplusTest.errors A B K L t := by
    induction t with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have := uk x
      simp only [delta,SurplusTest.errors,tally] at *
      grind
  have := d l
  have := triangle U (pick A C K) (takeItem A K) (takeItem B D) l
  have := triangle U (takeItem A K) (takeItem B L) (takeItem B D) l
  omega

theorem loss (test : BatchCells.Test α β γ) (cs : List β) (bs : List α)
    (coins : ∀ b ∈ bs, test.row b ∈ cs)
    (good : ∀ b ∈ bs, BatchCells.Good test b)
    (w p q c d s n : Nat)
    (run : ∀ M, BatchCells.bill test bs M ≤ p + 2*w + q + c)
    (lost : d + s ≤ n + p + bs.length) :
    d + s ≤ n + 4*w + 3*p + 2*q + 2*c := by
  have := BatchCells.bound test cs bs coins good _ run
  omega
end
end LinearMatroid.SurplusOrder
