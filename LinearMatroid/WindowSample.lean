import LinearMatroid.PairBudget

/-! Thin the columns to control competition in simultaneous windows.
A column is red with probability 1/(m+1). Use unnormalised counts. -/
namespace LinearMatroid.WindowSample
open Classical
noncomputable section
variable {α β : Type}

def put (R : Mask β) (x : β) (v : Prop) : Mask β :=
  fun y => if y = x then v else R y

def mass (m : Nat) : List β → (Mask β → Nat) → Nat
  | [], f => f (fun _ => False)
  | x::xs, f => mass m xs (fun R => f (put R x True)) +
      m * mass m xs (fun R => f (put R x False))

theorem linear (m : Nat) (cs : List β) (f g : Mask β → Nat) :
    mass m cs (fun R => f R + g R) = mass m cs f + mass m cs g := by
  induction cs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    simp only [mass]
    rw [ih,ih,Nat.mul_add]
    omega

theorem mono (m : Nat) (cs : List β) (f g : Mask β → Nat)
    (h : ∀ R, f R ≤ g R) : mass m cs f ≤ mass m cs g := by
  induction cs generalizing f g with
  | nil => exact h _
  | cons x xs ih =>
    exact Nat.add_le_add (ih _ _ (fun R => h _)) (Nat.mul_le_mul_left m (ih _ _ (fun R => h _)))

theorem const (m : Nat) (cs : List β) (n : Nat) :
    mass m cs (fun _ => n) = (m+1)^cs.length * n := by
  induction cs with
  | nil => simp [mass]
  | cons x xs ih =>
    simp only [mass,ih,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_right_comm, Nat.mul_succ,Nat.mul_comm m,Nat.add_comm]

theorem own (m : Nat) (cs : List β) (x : β) (hx : x ∈ cs) (f : Mask β → Nat)
    (fair : ∀ R S : Mask β, (∀ y, y ≠ x → R y = S y) → f R = f S) :
    mass m cs f = (m+1) * mass m cs (fun R => if R x then f R else 0) := by
  induction cs generalizing f with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases e : y = x
    · subst y
      have eq : (fun R => f (put R x False)) = fun R => f (put R x True) := by
        funext R; apply fair; intro z ne; simp [put,ne]
      simp only [mass,show ∀ R : Mask β, put R x True x by simp [put],
        show ∀ R : Mask β, ¬put R x False x by simp [put],ite_true,ite_false,eq,const,
        Nat.mul_zero,Nat.zero_add,Nat.succ_mul,Nat.add_comm]
    · have h := (List.mem_cons.mp hx).resolve_left (Ne.symm e)
      have a (v : Prop) := ih h (fun R => f (put R y v)) (by
        intro R S same; apply fair; intro z ne; simp [put,same z ne])
      simp only [mass,show ∀ (R : Mask β) (v : Prop), put R y v x = R x by simp [put,Ne.symm e]]
      rw [a True,a False,Nat.mul_add,Nat.mul_left_comm m (m+1)]

def score (xs : List α) (f : α → Mask β → Nat) (R : Mask β) :=
  (xs.map (fun x => f x R)).sum

def red (c : α → β) (f : α → Mask β → Nat) (x : α) (R : Mask β) :=
  if R (c x) then f x R else 0

theorem thin (m : Nat) (cs : List β) (xs : List α) (c : α → β)
    (f : α → Mask β → Nat) (incl : ∀ x ∈ xs, c x ∈ cs)
    (fair : ∀ x ∈ xs, ∀ R S : Mask β, (∀ y, y ≠ c x → R y = S y) → f x R = f x S) :
    mass m cs (score xs f) = (m+1) * mass m cs (score xs (red c f)) := by
  induction xs with
  | nil => change mass m cs (fun _ => 0) = (m+1) * mass m cs (fun _ => 0); simp [const]
  | cons x xs ih =>
    have h := ih (fun z hz => incl z (by simp [hz])) (fun z hz => fair z (by simp [hz]))
    have a : mass m cs (f x) = (m+1) * mass m cs (red c f x) :=
      own m cs (c x) (incl x (by simp)) (f x) (fair x (by simp))
    have e (g : α → Mask β → Nat) : score (x::xs) g =
        fun R => g x R + score xs g R := by funext R; simp [score]
    rw [e,e,linear,linear,a,h,Nat.mul_add]

theorem bound (m : Nat) (cs : List β) (xs ys : List α) (c : α → β)
    (f : α → Mask β → Nat) (ix : ∀ x ∈ xs, c x ∈ cs) (iy : ∀ y ∈ ys, c y ∈ cs)
    (fair : ∀ x ∈ xs, ∀ R S : Mask β, (∀ y, y ≠ c x → R y = S y) → f x R = f x S)
    (d w : Nat)
    (low : ∀ R, d ≤ score xs f R + score ys (red c (fun _ _ => 1)) R)
    (high : ∀ R, score xs (red c f) R ≤ w) :
    (m+1)*d ≤ (m+1)*((m+1)*w) + ys.length := by
  have a := mono m cs _ _ low
  have b := mono m cs _ _ high
  have t := thin m cs ys c (fun _ _ => 1) iy (by intros; rfl)
  have u : score ys (fun _ (_ : Mask β) => 1) = fun _ => ys.length := by
    clear t a low iy; funext R; induction ys with
    | nil => rfl
    | cons y ys ih =>
      change 1 + score ys (fun _ _ => 1) R = ys.length + 1
      rw [ih,Nat.add_comm]
  rw [u,const] at t
  rw [linear,thin m cs xs c f ix fair,const] at a
  rw [const] at b
  have v := Nat.mul_le_mul_left (m+1) (Nat.le_trans a
    (Nat.add_le_add_right (Nat.mul_le_mul_left (m+1) b) _))
  rw [Nat.mul_add,← t] at v
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := cs.length) (by omega : 0 < m+1))
  rw [Nat.mul_add]
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using v

def num (xs : List α) (c : α → β) := score xs (red c (fun _ _ => 1))

theorem half (cs : List β) (xs : List α) (c : α → β)
    (h : ∀ x ∈ xs, c x ∈ cs) :
    2^cs.length * xs.length = 2 * mass 1 cs (num xs c) := by
  have a := thin 1 cs xs c (fun _ _ => 1) h (by intros; rfl)
  have u : score xs (fun _ (_ : Mask β) => 1) = fun _ => xs.length := by
    clear a h; funext R; induction xs with
    | nil => rfl
    | cons y xs ih =>
      change 1 + score xs (fun _ _ => 1) R = xs.length + 1
      rw [ih,Nat.add_comm]
  rw [u,const] at a
  exact a

/-- D is the candidate side of the Hall obstruction. Retain also
N, the other active candidates. Only their blue members can win
without paying from the same red budget. -/
theorem linearLoss (cs : List β) (D N S : List α) (c : α → β)
    (f : α → Mask β → Nat)
    (idc : ∀ x ∈ D, c x ∈ cs) (inc : ∀ x ∈ N, c x ∈ cs)
    (isc : ∀ x ∈ S, c x ∈ cs)
    (fair : ∀ x ∈ D, ∀ R T : Mask β, (∀ y, y ≠ c x → R y = T y) → f x R = f x T)
    (w a b : Nat)
    (low : ∀ R, D.length + num N c R ≤ score D f R + score N (red c f) R +
        (a+b) + num S c R)
    (high : ∀ R, score D (red c f) R + score N (red c f) R ≤ w) :
    D.length + S.length + (D.length + N.length) ≤
      2*(b+S.length) + 2*a + 4*w := by
  have l := mono 1 cs _ _ low
  have h := mono 1 cs _ _ high
  rw [linear,linear,linear,linear,thin 1 cs D c f idc fair,const,const] at l
  rw [linear,const] at h
  have := half cs N c inc
  have := half cs S c isc
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := cs.length) (by decide : 0 < 2))
  simp only [Nat.mul_add,Nat.mul_left_comm (2^cs.length) 2,
    Nat.mul_left_comm (2^cs.length) 4]
  simp only [show 1+1 = 2 from rfl, Nat.mul_add] at l h
  omega

/-- Local defect d bounds the symmetric difference. The one-sided
charge w also takes the imbalance of the shores into account. -/
theorem leaf (x y inactive a b w d i j : Nat)
    (gap : 2*w + y ≤ d + x)
    (localBound : i + j + x ≤ 2*(y-inactive) + 2*a + 4*(w+b))
    (sub : inactive ≤ y) :
    y ≤ (x + (y-inactive) - (i+j)) + 2*d + 2*a + 4*b := by omega

/-- Missing labels on the Y shore telescope over a rank split. -/
theorem combine (y pairs d a b p k h n : Nat)
    (budget : d ≤ k + 2*p) (shore : y+h = n)
    (leaves : y ≤ pairs + 2*d + 2*a + 4*b) :
    n ≤ pairs + h + 2*k + 4*p + 2*a + 4*b := by omega
end
end LinearMatroid.WindowSample
