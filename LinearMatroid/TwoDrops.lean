import LinearMatroid.CountCover

/-! Compress marginal ranges using their two endpoints on legal ideals. -/
namespace LinearMatroid.TwoDrops
open CountRepair CountCover SwapComponents Classical
noncomputable section
variable {α : Type} {p : α → α → Prop} {f : Poly α}

/-- Legal values lie in [lo,hi]. No comparable pair can decrease
strictly while both values are interior. -/
structure Bands (f : Poly α) (p : α → α → Prop) where
  lo : α → Nat
  hi : α → Nat
  bounds : ∀ {S x}, ideal p S → avail p S x → lo x ≤ inc f x S ∧ inc f x S ≤ hi x
  middle : ∀ {A B x}, ideal p A → ideal p B → avail p A x → avail p B x →
    Sub A B → inc f x A < hi x → lo x < inc f x B → inc f x A = inc f x B

variable (b : Bands f p)

def level (S : Mask α) (x : α) :=
  if inc f x S = b.lo x then 0 else if inc f x S = b.hi x then 2 else 1

theorem capTwo (S : Mask α) (x : α) : level b S x ≤ 2 := by
  unfold level; repeat' first | split | omega

theorem change {A B : Mask α} {x : α} (a : ideal p A) (d : ideal p B)
    (u : avail p A x) (v : avail p B x) (h : Sub A B) :
    level b A x = level b B x +
      (if inc f x A = inc f x B then 0 else
        if inc f x A - inc f x B = b.hi x - b.lo x then 2 else 1) := by
  have := b.bounds a u
  have := b.bounds d v
  have := dr f x h v.1
  have := b.middle a d u v h
  unfold level
  repeat' first | split | omega

theorem after {S : Mask α} {x y : α} (s : ideal p S)
    (u : avail p S x) (v : avail p S y) (ne : x ≠ y) :
    ideal p (add y S) ∧ avail p (add y S) x := by
  refine ⟨?_, fun h => h.elim ne u.1, fun i h => Or.inr (u.2 i h)⟩
  intro i j ij hj
  exact Or.inr (hj.elim (fun e => v.2 i (e ▸ ij)) (s i j ij))

def aligned := ∀ {S x y}, ideal p S → avail p S x → avail p S y → x ≠ y →
  inc f x (add y S) < inc f x S →
  (inc f x S - inc f x (add y S) = b.hi x - b.lo x ↔
   inc f y S - inc f y (add x S) = b.hi y - b.lo y)

theorem transfer {S : Mask α} (x y : α) :
    inc f x S + inc f y (add x S) = inc f y S + inc f x (add y S) := by
  have := f.mono S (add x S) (fun _ h => Or.inr h)
  have := f.mono S (add y S) (fun _ h => Or.inr h)
  have := f.mono (add x S) (add y (add x S)) (fun _ h => Or.inr h)
  have a := f.mono (add y S) (add x (add y S)) (fun _ h => Or.inr h)
  have e : add x (add y S) = add y (add x S) := by funext i; simp [add,or_left_comm]
  unfold inc
  rw [e] at a ⊢
  omega

theorem uniform (h : ∀ x y, b.hi x - b.lo x = b.hi y - b.lo y) : aligned b := by
  intro S x y _ _ _ _ _
  have := transfer (f:=f) (S:=S) x y
  have := h x y
  omega

theorem square (ok : aligned b) {S : Mask α} (s : ideal p S)
    {x y : α} (u : avail p S x) (v : avail p S y) (ne : x ≠ y) :
    level b S x + level b (add x S) y = level b S y + level b (add y S) x := by
  obtain ⟨i,j⟩ := after s u v ne
  obtain ⟨k,l⟩ := after s v u (Ne.symm ne)
  have := dr f x (show Sub S (add y S) from fun _ h => Or.inr h) j.1
  have := transfer (f:=f) (S:=S) x y
  have := ok s u v ne
  rw [change b s i u j (fun _ h => Or.inr h), change b s k v l (fun _ h => Or.inr h)]
  repeat' first | split | omega

theorem helper (ok : aligned b) (irr : ∀ x, ¬ p x x)
    (xs : List α) (ord : order p xs) (full : ∀ x, x ∈ xs) :
    ∃ g : Mask α → Nat, ∀ S, ideal p S → ∀ x, avail p S x →
      g (add x S) = g S + level b S x :=
  ⟨integrate (level b) xs, fun S s x a =>
    integrateStep _ (square b ok) irr xs ord S s (fun y _ => full y) x (full x) a⟩

end
end LinearMatroid.TwoDrops
