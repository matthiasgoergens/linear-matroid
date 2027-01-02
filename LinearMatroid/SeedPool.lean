import LinearMatroid.GraphPools

/-! Passing a common seed to a pool, and the four tests forbidding
a rank-two pool in the Vamos example. -/
namespace LinearMatroid.SeedPool
open Freeze
variable {α : Type}

-- Only the local comparisons needed in the obstruction are assumed.
-- The quantities allow also polymatroid ranks scaled by a denominator.
theorem obstruction (b bc bd bcd cd total den : Nat)
    (first : den ≤ b) (thirdC : bc + den ≤ total) (thirdD : bd + den ≤ total)
    (both : 2*den ≤ cd) (mono : cd ≤ bcd) (sub : bcd + b ≤ bc + bd) :
    5*den ≤ 2*total := by omega

def one (i : α) : Mask α := fun j => j = i

theorem fourTests (Q : Rank α) (a b c d : α)
    (first : 0 < Q.r (one b))
    (thirdC : Q.r (add c (one b)) < Q.r (add a (add c (one b))))
    (thirdD : Q.r (add d (one b)) < Q.r (add a (add d (one b))))
    (both : 2 ≤ Q.r (add d (one c))) :
    3 ≤ Q.r (add a (add d (add c (one b)))) := by
  have sub := Q.diminish d (one b) (add c (one b)) (fun _ h => Or.inr h)
  have mono := (Q.step b (add d (one c))).1
  rw [show add b (add d (one c)) = add d (add c (one b)) by
        funext i; simp only [add,one]; grind] at mono
  have hc := (Q.step d (add a (add c (one b)))).1
  rw [show add d (add a (add c (one b))) = add a (add d (add c (one b))) by
        funext i; simp only [add]; grind] at hc
  have hd := (Q.step c (add a (add d (one b)))).1
  rw [show add c (add a (add d (one b))) = add a (add d (add c (one b))) by
        funext i; simp only [add]; grind] at hd
  have := obstruction _ _ _ _ _ (Q.r (add a (add d (add c (one b))))) 1
    first (Nat.le_trans thirdD hd) (Nat.le_trans thirdC hc) both mono sub
  omega

/-- Collapse a seed to proxies in an extension. For each target x its
proxy p x and x span each other modulo earlier labels D x.
On the proxy side an arbitrary dependence therefore transfers back. -/
def spans (M : Rank α) (S : Mask α) (x : α) := M.r (add x S) ≤ M.r S

theorem replaceOne (M : Rank α) (S : Mask α) (x y : α) (hy : spans M S y)
    (h : spans M (add y S) x) : spans M S x := by
  have inc := (M.step y (add x S)).1
  rw [show add y (add x S) = add x (add y S) by funext i; simp [add,or_left_comm]] at inc
  exact Nat.le_trans inc (Nat.le_trans h hy)

theorem collapse (M : Rank α) (D : α → Mask α) (p : α → α)
    (S : Mask α) (x : α) (prior : Sub (D x) S)
    (back : spans M (add (p x) (D x)) x)
    (early : List α) (was : ∀ y ∈ early, S y)
    (before : ∀ y ∈ early, Sub (D y) S)
    (forward : ∀ y ∈ early, spans M (add y (D y)) (p y))
    (wins : M.r S < M.r (add x S)) :
    let T : Mask α := fun z => ∃ y ∈ early, z = p y
    M.r T < M.r (add (p x) T) := by
  have big {U V : Mask α} {z : α} (h : Sub U V) (w : spans M U z) : spans M V z :=
    Nat.le_of_not_gt fun e => Nat.not_lt_of_le w (Rank.smaller h e)
  have gain : M.r S < M.r (add (p x) S) := by
    apply Nat.lt_of_not_ge
    intro h
    exact Nat.not_lt_of_le (replaceOne M S x (p x) h
      (big (fun _ e => Or.imp id (prior _) e) back)) wins
  have aux (l : List α) (hl : ∀ y ∈ l, y ∈ early) :
      let W : Mask α := fun z => S z ∨ ∃ y ∈ l, z = p y
      M.r W < M.r (add (p x) W) := by
    induction l with
    | nil => simpa using gain
    | cons y ys ih =>
      have mem := hl y (by simp)
      let W : Mask α := fun z => S z ∨ ∃ a ∈ ys, z = p a
      have h : M.r W < M.r (add (p x) W) := ih (fun z e => hl z (by simp [e]))
      have w : spans M W (p y) := by
        apply big _ (forward y mem)
        rintro z (rfl|e)
        · exact Or.inl (was _ mem)
        exact Or.inl (before y mem z e)
      rw [show (fun z => S z ∨ ∃ a ∈ y::ys, z = p a) = add (p y) W by
        funext z; simp only [W,add,List.mem_cons]; grind]
      exact Nat.lt_of_not_ge fun bad => Nat.not_lt_of_le (replaceOne M W _ _ w bad) h
  exact Rank.smaller (fun _ h => Or.inr h) (aux early (fun _ h => h))

/-- With Z contracted, every label in X is forced out by cheaper
predecessors. Restricting that scan to the complement does not affect
its remaining winners. -/
theorem drop (M : Rank α) (Z X : Mask α) (xs : List α)
    (hyp : ∀ i t, (∃ a, xs = a ++ i::t) → X i →
      spans M (LocalOrder.pool Z allItems t) i) :
    M.r (LocalOrder.pool Z (fun i => ¬ X i) xs) =
      M.r (LocalOrder.pool Z allItems xs) := by
  induction xs with
  | nil => congr 1; funext i; simp [LocalOrder.pool,seen]
  | cons i t ih =>
    let U := LocalOrder.pool Z (fun j => ¬ X j) t
    let V := LocalOrder.pool Z allItems t
    have uv : Sub U V := fun _ h => Or.imp id (fun a => ⟨a.1,trivial⟩) h
    have eq : M.r U = M.r V := ih (fun j s pos => by
      obtain ⟨a,h⟩ := pos
      exact hyp j s ⟨i::a,by simp [h]⟩)
    have bigger : LocalOrder.pool Z allItems (i::t) = add i V := by
      funext x; simp [LocalOrder.pool,V,seen,allItems,add,or_left_comm]
    rw [bigger]
    by_cases hx : X i
    · have step := M.step i V
      have lo : M.r (add i V) ≤ M.r V := hyp i t ⟨[],rfl⟩ hx
      rw [show LocalOrder.pool Z (fun j => ¬ X j) (i::t) = U by
        funext x; simp only [U,LocalOrder.pool,seen,List.mem_cons]; grind]
      omega
    rw [show LocalOrder.pool Z (fun j => ¬ X j) (i::t) = add i U by
      funext x; simp only [U,LocalOrder.pool,seen,List.mem_cons,add]; grind]
    have le := M.diminish i U V uv
    have mono := (M.step i V).1
    by_cases gain : M.r U < M.r (add i U)
    · have eq' : M.r (add i U) ≤ M.r (add i V) := by
        have step := LocalOrder.total M (add i U) allItems t
        rw [show LocalOrder.pool (add i U) allItems t = add i V by
          funext x; simp only [U,V,add,LocalOrder.pool,seen,allItems]; grind] at step
        omega
      omega
    have := M.step i U
    omega

theorem complementCost (n r x k : Nat) (bal : n = 2*r) (seed : k ≤ r)
    (size : x ≤ n) (room : r-k ≤ n-x) : (n-x)-(r-k)+x = r+k := by omega

/-- Sum over T pairs, dividing by T. Charge an arbitrary pool size
at the intersection u of the two affine estimates. -/
theorem price (c e h d u x y U V A B F loss : Rat)
    (positive : 0 ≤ c)
    (budget : U+V ≤ d+u*(x+y-1)+loss)
    (costA : A ≤ c*U)
    (costB : B ≤ e*V+h*y)
    (lower : F+c*u*(x+y-1) ≤ A+B)
    (slope : h = (c-e)*d) :
    F-c*d-c*loss ≤ (c-e)*(d*y-V) := by
  have := Rat.mul_le_mul_of_nonneg_left budget positive
  subst h
  grind

end LinearMatroid.SeedPool
