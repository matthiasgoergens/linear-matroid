import LinearMatroid.ChangedPivots

/-! Equal numbers of certified columns and rows cancel in a cocircuit
query. Count the exposed ends before peeling the simple graph of keys. -/
namespace LinearMatroid.ProjectionPorts
open ChangedPivots
variable {α : Type}

theorem room (M : Rank α) (A : Mask α) (cols : List α) :
    M.r (joinList A cols) ≤ M.r A + cols.length := by
  induction cols with
  | nil => simp [show joinList A [] = A by funext x; simp [joinList]]
  | cons z l ih =>
    have eq : joinList A (z::l) = add z (joinList A l) := by
      funext x; simp [joinList,add]; grind
    rw [eq,List.length_cons]
    have := M.step z (joinList A l)
    omega

theorem cancel (M : Rank α) (A : Mask α) (cols : List α) (r paths free extra : Nat)
    (fixed : M.r A + paths + free = r) (equal : cols.length ≤ paths + extra)
    (spare : extra < free) : M.r (joinList A cols) < r := by
  have := room M A cols
  omega

/-- Support of the column outside a hyperplane contains a row on
the outside too. All its visible active contacts were cancelled. -/
theorem expose (M : Rank α) (H : Mask α) (supp : List α) (y : α)
    (p : α → Nat) (C : Mask α)
    (span : M.r (add y (joinList (fun _ => False) supp)) ≤
      M.r (joinList (fun _ => False) supp))
    (escape : M.r H < M.r (add y H))
    (best : ∀ x ∈ supp, ¬H x → p y < p x)
    (cancelled : ∀ x ∈ supp, ¬H x → p y < p x → C y → H y) :
    ¬ C y ∧ ∃ x ∈ supp, ¬H x ∧ p y < p x := by
  obtain ⟨x,hx,h⟩ := spanHit M _ H supp y (fun _ a => False.elim a) span escape
  have fresh (z : α) (hz : M.r H < M.r (add z H)) : ¬H z := by
    intro a
    rw [show add z H = H by funext t; unfold add; grind] at hz
    omega
  have lt := best x hx (fresh x h)
  exact ⟨fun cy => fresh y escape (cancelled x hx (fresh x h) lt cy),
    x,hx,fresh x h,lt⟩

/-- Each split consumes one unit of the component budget. -/
inductive Cuts (t : Nat) : Nat → Nat → Prop where
  | leaf (v : Nat) (pos : 0 < v) : Cuts t v 0
  | split {a b i j cut : Nat} : Cuts t a i → Cuts t b j → cut ≤ t →
      Cuts t (a+b) (i+j+cut)

theorem lost {t v e : Nat} (c : Cuts t v e) : e+t ≤ t*v := by
  induction c with
  | leaf v pos => simpa using Nat.mul_le_mul_left t pos
  | split _ _ h l r => rw [Nat.mul_add]; omega

/-- If any surviving block contains a marked pair then t < d.
Otherwise a successful projection leaves at most v representatives. -/
theorem simple (v g t d e paid : Nat)
    (budget : 2*(t*v) ≤ g) (floor : g < 2*((t+1)*v))
    (cut : e ≤ t*v) (screen : t < d ∨ g ≤ e + paid + v) :
    g ≤ 2*paid + (2*d+2)*v := by
  rcases screen with small|ok
  · have h : (t+1)*v ≤ d*v := Nat.mul_le_mul_right v small
    simp only [Nat.add_mul,Nat.mul_assoc] at *
    omega
  · rw [Nat.add_mul]; omega

/-- W counts unknown rows. A paid test either retires a row or
adds a previously unknown contact to it. -/
theorem pass (w first pairs singles second witnesses triples g paid d v : Nat)
    (group : w = first + 2*pairs + singles) (few : singles ≤ v)
    (pair : pairs = second + witnesses)
    (triple : witnesses ≤ 3*triples + 3*g)
    (simpleBill : g ≤ 2*paid + (2*d+2)*v) :
    w ≤ 12*(first + second + triples + paid) + (12*d+13)*v := by
  simp only [Nat.add_mul,Nat.mul_assoc] at *
  omega

end LinearMatroid.ProjectionPorts
