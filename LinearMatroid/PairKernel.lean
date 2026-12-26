import LinearMatroid.OneCap

/-! Two capped ranks, with no simultaneous deficit before the global cap. -/
namespace LinearMatroid.PairKernel
open OneCap

def val (m h t u v : Nat) := min m (min t (min (u+h) (v+(m-h))))

variable {m h t u v : Nat}

theorem unitStep {a b c : Nat}
    (ht : t ≤ a ∧ a ≤ t+1) (hu : u ≤ b ∧ b ≤ u+1) (hv : v ≤ c ∧ c ≤ v+1) :
    val m h t u v ≤ val m h a b c ∧ val m h a b c ≤ val m h t u v + 1 := by
  unfold val; omega

-- If a nonconstant term blocks this addition, that term stays flat
-- and can only be superseded by the global cap.
theorem diminishing {a b c T U V A B C : Nat}
    (huv : t ≤ u+v) (hu : u ≤ U) (hv : v ≤ V)
    (st : t ≤ a ∧ a ≤ t+1) (su : u ≤ b ∧ b ≤ u+1) (sv : v ≤ c ∧ c ≤ v+1)
    (ST : T ≤ A ∧ A ≤ T+1) (SU : U ≤ B ∧ B ≤ U+1) (SV : V ≤ C ∧ C ≤ V+1)
    (dt : A+t ≤ a+T) (du : B+u ≤ b+U) (dv : C+v ≤ c+V)
    (bigU : T+B ≤ A+U) (bigV : T+C ≤ A+V)
    (gt : t+U ≤ T+u) (gv : t+V ≤ T+v) :
    val m h A B C + val m h t u v ≤ val m h a b c + val m h T U V := by
  have := unitStep (m := m) (h := h) ST SU SV
  by_cases hz : val m h t u v < val m h a b c
  · omega
  by_cases z : a = t
  · have h1 : A = T := by omega
    have h2 : B = U := by omega
    have h3 : C = V := by omega
    rw [h1,h2,h3]
    have := unitStep (m := m) (h := h) st su sv
    omega
  have l := unitStep (m := m) (h := h) st su sv
  by_cases full : m ≤ t ∧ m ≤ u+h ∧ m ≤ v+(m-h)
  · unfold val at *; omega
  have opt : (b = u ∧ u+h ≤ t) ∨ (c = v ∧ v+(m-h) ≤ t) := by
    unfold val at hz; omega
  suffices eq : val m h A B C ≤ val m h T U V by omega
  rcases opt with p|p <;> unfold val <;> omega

variable {α : Type}

/-- L is the free rank. U and V together cover its size on every set. -/
def glued (L U V : Rank α) (m h : Nat)
    (mu : Mono U) (mv : Mono V)
    (cover : ∀ X, L.r X ≤ U.r X + V.r X)
    (gu : ∀ X Y, Sub X Y → L.r X + U.r Y ≤ L.r Y + U.r X)
    (gv : ∀ X Y, Sub X Y → L.r X + V.r Y ≤ L.r Y + V.r X) : Rank α where
  r X := val m h (L.r X) (U.r X) (V.r X)
  zero := by simp [val,L.zero]
  step x X := unitStep (L.step x X) (U.step x X) (V.step x X)
  diminish x X Y s := diminishing (cover X) (mu X Y s) (mv X Y s)
    (L.step x X) (U.step x X) (V.step x X)
    (L.step x Y) (U.step x Y) (V.step x Y)
    (L.diminish x X Y s) (U.diminish x X Y s) (V.diminish x X Y s)
    (gu Y (add x Y) (fun _ z => Or.inr z)) (gv Y (add x Y) (fun _ z => Or.inr z))
    (gu X Y s) (gv X Y s)

theorem pairRanks (j : Nat) (size : 2*h ≤ m) (lower : j ≤ v) :
    val m h (2*j) j v = min m (min (2*j) (j+h)) := by unfold val; omega

theorem recover (g : Nat) (size : h ≤ m) (rank : g ≤ h)
    (count : g ≤ t) (met : m-h ≤ u) :
    val m h (m-h+t) u g = m-h+g := by unfold val; omega

theorem floorRank (paired : t ≤ 2*u) :
    min (2*t) (min (t+2*h) (2*(m-h))) ≤ 2*val m h t u v := by
  unfold val; omega

theorem dual {g e a : Nat} (size : h ≤ m)
    (pairs : t+e = 2*m) (complement : a+t = m+u)
    (core : v+e = m+g) :
    val m h t u v + m = t + val m h e a g := by
  unfold val; omega
-- First m labels determine which one of the two caps to use.
theorem choose {w : Nat} (high : h ≤ w)
    (side : t+w ≤ m+v ∨ w ≤ v) :
    val m h t u v = min m (min t (u+h)) := by unfold val; omega

theorem other {w z : Nat} (cover : m ≤ w+z) (low : z < h)
    (side : t+w ≤ m+u ∨ w ≤ u) :
    val m h t u v = min m (min t (v+(m-h))) := by unfold val; omega

theorem hidden {c d : Nat} (counts : t ≤ c+v+h) (active : d ≤ v)
    (size : m = 4*h)
    (change : val m h t u v < min m (min t (u+h))) : d+h < c := by
  unfold val at change; omega

-- A strong mate cannot be needed for a dependency on the target
-- if it still raises rank after adding the whole target.
theorem strip (M : Rank α) {A B : Mask α} (sub : Sub A B) (s x : α)
    (strong : M.r (add x B) < M.r (add s (add x B)))
    (dep : M.r (add x (add s B)) = M.r (add s B)) :
    M.r (add x B) = M.r B ∧ M.r A < M.r (add s A) := by
  have e : add s (add x B) = add x (add s B) := by
    funext y; unfold add; grind
  have a := Rank.smaller (fun y hy => Or.inr (sub y hy)) strong
  have := M.step s B
  have := M.step x B
  rw [e] at strong
  exact ⟨by omega,a⟩

-- At two adjacent h-block contexts, compare with their union.
-- If the pair still adds one, a nonloop cannot become a loop.
theorem persist (M : Rank α) {A B : Mask α} (sub : Sub A B) (x y : α)
    (pairA : M.r (add y (add x A)) = M.r A + 1)
    (pairB : M.r (add y (add x B)) = M.r B + 1)
    (live : M.r A < M.r (add x A)) : M.r B < M.r (add x B) := by
  have := M.diminish y (add x A) (add x B) (fun z hz => Or.imp_right (sub z) hz)
  omega

end LinearMatroid.PairKernel
