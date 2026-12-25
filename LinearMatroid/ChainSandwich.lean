import LinearMatroid.SortedMinor
import LinearMatroid.ExchangePacking

/-! Early and late slots certify both sides of a known chain. -/
namespace LinearMatroid.ChainSandwich
open Classical
noncomputable section
variable {α : Type}

/-- The tail in an expensive-first list consists of cheaper labels.
Moving all outsiders later can only add chain winners. -/
theorem sandwich (M : Rank α) (x : α) (early actual late : List α)
    (first : late ⊆ actual) (last : actual ⊆ early) :
    (takeItem M allItems x early → takeItem M allItems x actual) ∧
    (takeItem M allItems x actual → takeItem M allItems x late) := by
  exact ⟨fun h => ⟨trivial,Rank.smaller (fun _ p => ⟨last p.1,trivial⟩) h.2⟩,
         fun h => ⟨trivial,Rank.smaller (fun _ p => ⟨first p.1,trivial⟩) h.2⟩⟩

/-- B is the late basis. S consists of chain labels that win late and
lose early. Positions are one-based, slots count cheaper chain labels.
Only nonmembers of B need forecasts, of the last partner in the chain.
The Hall argument uses the entire early order, without restriction to
the union of the two bases. -/
theorem uncertainty (M : Rank α) (B S C : Mask α) (support : α → Mask α)
    (ins : ∀ x b, support x b → B b)
    (span : ∀ x, M.r (add x (support x)) ≤ M.r (support x))
    (xs : List α) (full : ∀ x, x ∈ xs)
    (basis : M.r (SharedSample.frozen B S) + sizeOfMask (fun y => B y ∧ S y) xs =
      M.r allItems)
    (lost : ∀ x t, (∃ l, xs = l ++ x::t) → S x → B x ∧ ¬takeItem M allItems x t)
    (lo hi position forecast : α → Nat)
    (chain : ∀ x, S x → C x)
    (internal : ∀ x t, (∃ l, xs = l ++ x::t) → ¬ B x → C x →
      ∀ b, C b → support x b → b ∈ t)
    (early : ∀ x t, (∃ l, xs = l ++ x::t) → ¬ C x →
      ∀ b, C b → b ∉ t → lo x < position b)
    (last : ∀ x, ¬ B x → ¬ C x → ∀ b, C b → support x b →
      position b ≤ forecast x ∧ forecast x ≤ hi x) :
    sizeOfMask S xs ≤ sizeOfMask
      (fun x => ¬ B x ∧ ¬ C x ∧ lo x < forecast x ∧ forecast x ≤ hi x) xs := by
  apply Nat.le_trans (ExchangePacking.hall M B S support ins span xs full basis lost)
  suffices aux : ∀ ys : List α, (∃ l, xs = l ++ ys) →
      tally (fun x t => ¬B x ∧ ∃ b, S b ∧ support x b ∧ b ∉ t) ys ≤
      sizeOfMask (fun x => ¬ B x ∧ ¬ C x ∧ lo x < forecast x ∧ forecast x ≤ hi x) ys
    from aux xs ⟨[],rfl⟩
  intro ys
  induction ys with
  | nil => intro; exact Nat.le_refl _
  | cons x t ih =>
    intro tail
    have hit (h : ¬B x ∧ ∃ b, S b ∧ support x b ∧ b ∉ t) :
        ¬ B x ∧ ¬ C x ∧ lo x < forecast x ∧ forecast x ≤ hi x := by
      obtain ⟨out,b,s,sup,miss⟩ := h
      have c := chain b s
      have u : ¬ C x := fun a => miss (internal x t tail out a b c sup)
      obtain ⟨p,q⟩ := last x out u b c sup
      exact ⟨out,u,Nat.lt_of_lt_of_le (early x t tail u b c miss) p,q⟩
    obtain ⟨l,e⟩ := tail
    have sub := ih ⟨l++[x],by simp [e]⟩
    unfold sizeOfMask at sub ⊢
    simp only [tally]
    apply Nat.add_le_add _ sub
    split <;> split <;> grind

theorem volume {β : Type} [DecidableEq β]
    {D u d c : Nat} {a : β} {menu final : List β}
    (tr : ChainProbe.Trace (3*D) a menu u d final) (mem : a ∈ menu)
    (count : menu.length ≤ 2^(2*u)) (uncertain : c ≤ d) :
    D*(u+c) ≤ (D+1)*u := by
  have h := ChainProbe.errors tr mem count
  have := Nat.mul_le_mul_left D uncertain
  rw [Nat.mul_assoc] at h
  rw [Nat.mul_add,Nat.add_mul,Nat.one_mul]
  omega

end
end LinearMatroid.ChainSandwich
