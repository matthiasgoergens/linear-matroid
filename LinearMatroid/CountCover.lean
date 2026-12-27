import LinearMatroid.CountRepair
import LinearMatroid.SwapComponents

/-! When one greedy vector determines another, up to a per-key error. -/
namespace LinearMatroid.CountCover
open CountRepair SwapComponents
variable {α : Type}

def inc (f : Poly α) (x : α) (A : Mask α) := f.f (add x A) - f.f A

theorem dr (f : Poly α) (x : α) {A B : Mask α} (ab : Sub A B) (off : ¬ B x) :
    inc f x B ≤ inc f x A := by
  have a := f.sub (add x A) B
  have i : (fun y => add x A y ∧ B y) = A := by
    funext y; unfold add; specialize ab y; grind
  have u : (fun y => add x A y ∨ B y) = add x B := by
    funext y; unfold add; specialize ab y; grind
  rw [i,u] at a
  unfold inc
  omega

/-- The public vector given by the helper, written as a modular sum.
Every prefix of every order giving this vector is tight. -/
structure Base (g : Poly α) where
  sum : Mask α → Nat
  modular (A B : Mask α) : sum (cap A B) + sum (cup A B) = sum A + sum B
  bounded (A : Mask α) : sum A ≤ g.f A

variable {g : Poly α}

def tight (v : Base g) (S : Mask α) := v.sum S = g.f S

theorem meet (v : Base g) {A B : Mask α} (a : tight v A) (b : tight v B) :
    tight v (cap A B) := by
  have h := g.sub A B
  change g.f (cap A B) + g.f (cup A B) ≤ _ at h
  have := v.modular A B
  have := v.bounded (cup A B)
  have := v.bounded (cap A B)
  unfold tight at *
  omega

theorem same (v : Base g) (x : α) {A B : Mask α} (ab : Sub A B)
    (off : ¬ B x) (a : tight v A) (b : tight v B)
    (ax : tight v (add x A)) (bx : tight v (add x B)) :
    inc g x A = inc g x B := by
  have h := v.modular (add x A) B
  rw [show cap (add x A) B = A by funext y; unfold cap add; specialize ab y; grind,
      show cup (add x A) B = add x B by funext y; unfold cup add; specialize ab y; grind] at h
  unfold tight at *
  unfold inc
  omega

def covers (p : α → α → Prop) (f g : Poly α) (x : α) (k : Nat) :=
  ∀ A B, ideal p A → ideal p B → avail p A x → avail p B x → Sub A B →
    inc g x A = inc g x B → inc f x A ≤ inc f x B + k

/-- A bound tested only on nested contexts applies to arbitrary contexts
of two runs returning the same helper vector. Swap A and B for the reverse. -/
theorem decode {p : α → α → Prop} {f : Poly α} {x : α} {k : Nat}
    (ok : covers p f g x k) (v : Base g) {A B : Mask α}
    (ai : ideal p A) (bi : ideal p B) (xa : avail p A x) (xb : avail p B x)
    (a : tight v A) (b : tight v B) (ax : tight v (add x A)) (bx : tight v (add x B)) :
    inc f x A ≤ inc f x B + k := by
  have ci := idealsCap ai bi
  have xc : avail p (cap A B) x :=
    ⟨fun h => xa.1 h.1, fun y h => ⟨xa.2 y h,xb.2 y h⟩⟩
  have cx := meet v ax bx
  rw [show cap (add x A) (add x B) = add x (cap A B) by funext y; unfold cap add; grind] at cx
  have sub : Sub (cap A B) B := fun _ h => h.2
  have eq := same v x sub xb.1 (meet v a b) b cx bx
  exact Nat.le_trans (dr f x (fun _ h => h.1) xa.1)
    (ok _ _ ci bi xc xb sub eq)

/-- If x sees no drop over an interval, each intervening y has identical
marginal whether x comes first or last. -/
theorem slide (g : Poly α) (x y : α) {A S B : Mask α}
    (asub : Sub A S) (bsub : Sub (add y S) B) (off : ¬ B x)
    (equal : inc g x A = inc g x B) :
    inc g y (add x S) = inc g y S := by
  have a := dr g x asub (fun h => off (bsub x (Or.inr h)))
  have b := dr g x bsub off
  have c := g.mono S (add x S) (fun _ h => Or.inr h)
  have d := g.mono (add y S) (add x (add y S)) (fun _ h => Or.inr h)
  have e := dr g x (show Sub S (add y S) from fun _ h => Or.inr h)
    (fun h => off (bsub x h))
  unfold inc at *
  rw [show add y (add x S) = add x (add y S) by funext z; simp [add,or_left_comm]]
  omega

end LinearMatroid.CountCover
