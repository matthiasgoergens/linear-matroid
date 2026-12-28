import LinearMatroid.FaceVotes

/-! A face certificate from any antichain, even at nonoptimal counts. -/
namespace LinearMatroid.FaceWidth
open Classical FaceVotes HalfVotes LocalOrder
variable {α : Type}

theorem uncovered (T : Mask (Mask α)) (w : α → Nat) (S D R : Mask α)
    (covering : ∀ x y, S x → S y → edge T w x y → D x ∨ R y) :
    let A := fun x => S x ∧ ¬ D x ∧ ¬ R x
    ∀ x y, A x → A y → ¬ edge T w x y := by
  intro A x y hx hy xy
  exact (covering x y hx.1 hy.1 xy).elim hx.2.1 hy.2.2

def vote (K : Rank α) (P A : Mask α) (x : α) :=
  A x ∧ K.r P < K.r (add x P)

theorem closed (K : Rank α) (T : Mask (Mask α)) (w : α → Nat) (A : Mask α) :
    let P := plus (edge T w) A
    Closed T w (fun x => vote K P A x ∨ P x) := by
  intro P
  exact forward _ A (vote K P A) (fun h g => along h g) (fun _ h => h.1)

/-- Rank over P increases once for each positive vote in the sublist.
This also applies to the opposite sublist where the increase is zero. -/
theorem increments (K : Rank α) (T : Mask (Mask α)) (w : α → Nat)
    (inj : ∀ x y, w x = w y → x = y)
    (sep : ∀ U, T U → Separate K U) (A P : Mask α)
    (stable : ∀ x y, A x → A y → ¬edge T w x y)
    (ys : List α) (nd : ys.Nodup) (sub : ∀ x ∈ ys, A x) :
    K.r (pool P allItems ys) = K.r P + sizeOfMask (vote K P A) ys := by
  induction ys with
  | nil =>
    rw [show pool P allItems [] = P by funext x; simp [pool,seen]]
    rfl
  | cons x t ih =>
    obtain ⟨fresh,nt⟩ := List.nodup_cons.mp nd
    have tail : ∀ y ∈ t, A y := fun y h => sub y (by simp [h])
    have ax := sub x (by simp)
    specialize ih nt tail
    have h := isolated K T w inj sep A P stable x ax t
      (fun y hy => ⟨tail y hy,fun eq => fresh (eq ▸ hy)⟩)
    rw [show pool P allItems (x::t) = add x (pool P allItems t) by
      funext i; simp [pool,seen,add,allItems]; grind]
    have := K.step x P
    simp only [sizeOfMask,tally,vote,ax,true_and] at ih ⊢
    split <;> omega

/-- Exact score identity for opposite roundings, followed by the
robust error bound with a local deficit on the opposite rounding. -/
theorem robust (r p a i q l kQ kL errors deficit : Nat)
    (pos : q = p+i) (neg : l+i = p+a) (gain : kQ = kL+i)
    (half : l ≤ 2*kL+deficit) (charge : errors+2*kQ ≤ r+q) :
    2*kQ+l = 2*kL+q+a ∧ errors+a ≤ r+deficit := by omega

end LinearMatroid.FaceWidth
