import LinearMatroid.TriangularTest
import LinearMatroid.PairBudget

/-! Recompute the second optimum after fixing the first. Charge an ordered
list of crossing edges by comparing the two supports at different bases. -/
namespace LinearMatroid.Refit
open Classical Freeze LocalOrder SampleCut PairBudget TriangularTest
noncomputable section
variable {α β : Type}

def rest (Y : Mask α) (es : List (α × α)) : Mask α :=
  fun y => Y y ∧ ∀ e ∈ es, e.2 ≠ y

/-- On a colour-selected sublist, the first support still needs its
partner, and neither support needs any later partner. -/
theorem scan (M : Rank α) (U A B Y : Mask α) (es : List (α × α))
    (inside : ∀ e ∈ es, U e.1 ∧ U e.2 ∧ Y e.2)
    (unique : (es.map Prod.snd).Nodup)
    (tests : ∀ e ∈ es, ∀ L : List (α × α), List.Sublist (e :: L) es →
      let S := rest Y (e::L)
      M.r (join S A) < M.r (add e.1 (join S A)) ∧
      M.r (add e.1 (join (rest Y L) A)) ≤ M.r (join (rest Y L) A) ∧
      M.r (add e.1 (join S B)) ≤ M.r (join S B)) :
    Scan M A B U (rest Y es) es.length := by
  induction es with
  | nil => exact .done
  | cons e L ih =>
    obtain ⟨hx,hy,mem⟩ := inside e (by simp)
    simp only [List.map_cons,List.nodup_cons] at unique
    have eq : add e.2 (rest Y (e::L)) = rest Y L := by
      funext y
      have ne : ∀ f ∈ L, f.2 ≠ e.2 := fun f hf he =>
        unique.1 (List.mem_map.mpr ⟨f,hf,he⟩)
      by_cases h : y = e.2
      · subst y
        simp [add,rest,mem]
        exact fun a b => ne (a,b)
      simp [add,rest,h,Ne.symm h]
    obtain ⟨a,b,c⟩ := tests e (by simp) L (List.Sublist.refl _)
    refine .step hx hy a (by rw [eq]; exact b) c ?_
    rw [eq]
    exact ih (fun f hf => inside f (by simp [hf])) unique.2
      (fun f hf l hl => tests f (by simp [hf]) l (hl.cons e))

def chosen (col : α → β) (es : List (α × α)) (S : Mask β) :=
  es.filter fun e => decide (S (col e.1) ∧ ¬ S (col e.2))

theorem average (col : α → β) (cs : List β) (es : List (α × α))
    (differs : ∀ e ∈ es, col e.1 ∈ cs ∧ col e.2 ∈ cs ∧ col e.1 ≠ col e.2) :
    4 * mass cs (fun S => (chosen col es S).length) =
      es.length * mass cs (fun _ => 1) := by
  induction es with
  | nil =>
    suffices mass cs (fun _ => 0) = 0 by simp [chosen,this]
    have := linear cs (fun _ => 0) (fun _ => 0)
    simp at this
    exact this
  | cons e l ih =>
    obtain ⟨u,v,ne⟩ := differs e (by simp)
    have eq : (fun S => (chosen col (e::l) S).length) =
        fun S => (chosen col l S).length + edge (col e.1) (col e.2) S := by
      funext S
      by_cases h : S (col e.1) ∧ ¬ S (col e.2) <;> simp [chosen,edge,h]
    rw [eq,linear,List.length_cons,Nat.add_mul,Nat.one_mul]
    have := ih (fun f hf => differs f (by simp [hf]))
    have := quarter cs _ _ u v ne
    omega

theorem cap (cs : List β) (f : Mask β → Nat) (k : Nat) (h : ∀ S, f S ≤ k) :
    mass cs f ≤ k * mass cs (fun _ => 1) ∧ 0 < mass cs (fun _ => 1) := by
  induction cs generalizing f with
  | nil => simpa [mass] using h (fun _ => False)
  | cons x xs ih =>
    have a := ih f h
    have b := ih (fun S => f (SampleCut.flip x S)) (fun _ => h _)
    simp only [mass,Nat.mul_add]
    omega

/-- B includes the missing members of the original second basis.
Its rank alone suffices to pay for all ordered witnesses. -/
theorem crossing (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (U A B Y : Mask α) (col : α → β) (cs : List β) (es : List (α × α))
    (differs : ∀ e ∈ es, col e.1 ∈ cs ∧ col e.2 ∈ cs ∧ col e.1 ≠ col e.2)
    (yu : Sub Y U)
    (checks : ∀ S, let l := chosen col es S
                   Scan M A B U (rest Y l) l.length) :
    es.length ≤ 4 * M.r B := by
  have h (S : Mask β) : (chosen col es S).length ≤ M.r B := by
    have := TriangularTest.bill xs full (checks S) (T := rest Y (chosen col es S))
      (fun _ => id) (fun x hx => yu x hx.1) rfl
    have gap := DotLayers.anti (M := M) xs full B
      (A := fun _ => False) (B := rest Y (chosen col es S)) (fun _ h => h.elim)
    have eq : join (fun _ => False) B = B := by funext x; simp [join]
    unfold DotLayers.gap at gap this
    rw [eq] at gap
    omega
  obtain ⟨le,pos⟩ := cap cs _ _ h
  have eq := average col cs es differs
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc]
  omega

end
end LinearMatroid.Refit
