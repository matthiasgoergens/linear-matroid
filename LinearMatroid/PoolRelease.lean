import LinearMatroid.ActiveRelease

/-! Compress a child release to a shared pool after fixing its local
nominees. M is already the child minor with irrelevant labels looped. -/
namespace LinearMatroid.PoolRelease
open Classical LocalOrder
noncomputable section
variable {α : Type}

def forecast (M : Rank α) (L C : Mask α) (x : α) (t : List α) :=
  L x ∨ pick M L (fun y => C y ∧ ¬ L y) x t

theorem missed (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (L C : Mask α) (safe : ∀ x t, (∃ a, xs = a ++ x::t) →
      L x → takeItem M allItems x t)
    (x : α) (t : List α) (pos : ∃ a, xs = a ++ x::t)
    (win : takeItem M allItems x t) :
    (¬ forecast M L C x t) ↔ ¬ L x ∧ ¬ C x := by
  have h := residual M xs full L allItems (fun y u e => ⟨safe y u e,fun _ => trivial⟩)
  constructor
  · intro no
    have free : ¬ L x := fun l => no (.inl l)
    have w := (h x t pos free).mp win
    refine ⟨free,fun c => no (.inr ⟨⟨c,free⟩,Rank.smaller ?_ w.2⟩)⟩
    intro y a
    exact a.imp_right (fun z => ⟨z.1,trivial,z.2.2⟩)
  · rintro ⟨l,c⟩ (a|b)
    · exact l a
    · exact c b.1.1

theorem errors (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (L C : Mask α) (safe : ∀ x t, (∃ a, xs = a ++ x::t) →
      L x → takeItem M allItems x t) :
    tally (fun x t => ¬ (takeItem M allItems x t ↔ forecast M L C x t)) xs ≤
      2*tally (fun x t => takeItem M allItems x t ∧ ¬ L x ∧ ¬ C x) xs := by
  let G := takeItem M allItems
  let A := forecast M L C
  let Y : Mask α := fun y => C y ∧ ¬ L y
  have bound (ys : List α) (suf : ∃ a, xs = a ++ ys) :
      tally (fun x t => ¬ (G x t ↔ A x t)) ys + tally G ys ≤
      2*tally (fun x t => G x t ∧ ¬ L x ∧ ¬ C x) ys +
      (tally (takeItem M L) ys + tally (pick M L Y) ys) := by
    induction ys with
    | nil => simp [tally]
    | cons x t ih =>
      obtain ⟨a,e⟩ := suf
      have prev := ih ⟨a ++ [x],by simp [e]⟩
      have pos : ∃ b, xs = b ++ x::t := ⟨a,e⟩
      have good : L x → takeItem M L x t :=
        fun l => restrict_take (fun _ _ => trivial) l (safe x t pos l)
      have m : G x t → ((¬ A x t) ↔ ¬ L x ∧ ¬ C x) :=
        missed M xs full L C safe x t pos
      have eq : A x t ↔ L x ∨ pick M L Y x t := Iff.rfl
      simp only [tally]
      grind
  have b := bound xs ⟨[],rfl⟩
  have g : tally G xs = M.r allItems := by
    unfold G
    rw [greedy_rank,show seen allItems xs = allItems by funext y; simp [seen,full,allItems]]
  have l := greedy_rank M L xs
  rw [show seen L xs = L by funext y; simp [seen,full]] at l
  have r := total M L Y xs
  have d := total M (pool L Y xs) allItems xs
  rw [show pool (pool L Y xs) allItems xs = allItems by funext y; simp [pool,seen,full,allItems]] at d
  change tally (fun x t => ¬ (G x t ↔ A x t)) xs ≤
    2*tally (fun x t => G x t ∧ ¬ L x ∧ ¬ C x) xs
  omega
end

/-- Log of the node budget. The two factors in the fanout pay
respectively for the sparse correction and the dense pool solver. -/
def depth (l : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => 3*depth l j + 2*l + 4*j

theorem schedule (l j : Nat) (hl : 1 ≤ l) :
    depth l j + 2*l + 2*j ≤ 2*l*3^j := by
  induction j with
  | zero => simp [depth]
  | succ j ih =>
    rw [depth,Nat.pow_succ,← Nat.mul_assoc]
    omega

end LinearMatroid.PoolRelease
