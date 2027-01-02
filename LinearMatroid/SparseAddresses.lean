import LinearMatroid.GridOmission
import LinearMatroid.SealForest

/-! Recovery from a one-sided dominating set, and the search budget. -/
namespace LinearMatroid.SparseAddresses
variable {α : Type}

/-- With a fixed oriented exchange graph, the addresses of a set
of outsiders hitting each winner in its bucket determine all live
addresses. Vertices outside 'live' are blank. -/
theorem unique (edge : α → α → Prop) (win live selected : α → Prop)
    (b c : α → Nat) (known : ∀ i, selected i → b i = c i)
    (forwardB : ∀ x y, edge x y → b x ≤ b y)
    (forwardC : ∀ x y, edge x y → c x ≤ c y)
    (hitB : ∀ x, live x → win x → ∃ y, selected y ∧ edge x y ∧ b x = b y)
    (hitC : ∀ x, live x → win x → ∃ y, selected y ∧ edge x y ∧ c x = c y)
    (backB : ∀ y, live y → ¬win y → ∃ x, live x ∧ win x ∧ edge x y ∧ b x = b y)
    (backC : ∀ y, live y → ¬win y → ∃ x, live x ∧ win x ∧ edge x y ∧ c x = c y) :
    ∀ i, live i → b i = c i := by
  have winners : ∀ i, live i → win i → b i = c i := by
    intro i l w
    obtain ⟨x,hx,ex,bx⟩ := hitB i l w
    obtain ⟨y,hy,ey,cy⟩ := hitC i l w
    have := forwardC _ _ ex
    have := forwardB _ _ ey
    have := known x hx
    have := known y hy
    omega
  intro i l
  by_cases w : win i
  · exact winners i l w
  obtain ⟨x,lx,wx,ex,bx⟩ := backB i l w
  obtain ⟨y,ly,wy,ey,cy⟩ := backC i l w
  have := forwardC _ _ ex
  have := forwardB _ _ ey
  have := winners x lx wx
  have := winners y ly wy
  omega

/-- Nomination with arbitrary error penalty K. Initial suspensions
count too. If no round is profitable, there are few designated rows. -/
theorem nominations (h w : Nat → Nat) (d K z : Nat)
    (step : ∀ i, i < d → h (i+1) ≤ h i + w i)
    (score : ∀ i, i ≤ d → w i ≤ K*h i + z) :
    w d ≤ (K+1)^d * (K*h 0 + z) := by
  have aux (i : Nat) (le : i ≤ d) : K*h i + z ≤ (K+1)^i * (K*h 0 + z) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have s := Nat.mul_le_mul_left K (step i le)
      have b := Nat.mul_le_mul_left K (score i (by omega))
      have t := Nat.mul_le_mul_left (K+1) (ih (by omega))
      rw [Nat.pow_succ,Nat.mul_comm (_ ^ i),Nat.mul_assoc]
      rw [Nat.mul_add] at s
      rw [Nat.add_mul,Nat.one_mul] at t
      omega
  exact Nat.le_trans (score d (by omega)) (aux d (by omega))

/-- When the CDF first crosses half, either the left or right
boundary of its jump gives both sides mass at least delta/2. -/
theorem split (before atom after delta : Rat)
    (sum : before+atom+after = 1) (lo : 2*before ≤ 1) (hi : 2*after ≤ 1)
    (light : atom ≤ 1-delta) :
    (delta ≤ 2*before ∧ delta ≤ 2*(atom+after)) ∨
    (delta ≤ 2*(before+atom) ∧ delta ≤ 2*after) := by grind

theorem search (cost delta info given prep j : Rat)
    (jpos : 0 ≤ j) (nonneg : 0 ≤ cost)
    (room : 4 ≤ j*delta)
    (queries : delta*cost ≤ 2*info)
    (budget : j*info ≤ j*given+prep+cost) :
    j*delta*cost ≤ 4*(j*given+prep) := by
  have := Rat.mul_le_mul_of_nonneg_left queries jpos
  have := Rat.mul_le_mul_of_nonneg_right room nonneg
  grind

/-- Chain rule: charge a partial vector both through its description
given the basis and through the residual description after search. -/
theorem sandwich (entropy residual conditional joint known leak : Rat)
    (chain : entropy = residual + known)
    (more : known ≤ joint)
    (data : joint ≤ leak + conditional) :
    entropy ≤ residual + leak + conditional := by grind

theorem prediction (n c errors blanks delta entropy : Rat)
    (stopped : errors ≤ delta*n + 2*blanks)
    (splits : delta*c ≤ 2*entropy)
    (pos : 0 ≤ delta) :
    delta*(c+errors) ≤ 2*entropy + delta*delta*n + 2*delta*blanks := by
  have := Rat.mul_le_mul_of_nonneg_left stopped pos
  grind

end LinearMatroid.SparseAddresses
