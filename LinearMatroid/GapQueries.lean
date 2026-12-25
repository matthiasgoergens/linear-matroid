import LinearMatroid.SwapQueries

/-! One nonadaptive round for a set between two greedy answers. -/
namespace LinearMatroid.GapQueries
open SwapComponents Classical
noncomputable section
variable {α : Type} {p : α → α → Prop} {Q L : Rank α} {x : α}

def conflict (Q L : Rank α) (p : α → α → Prop) (x : α) (A B : Mask α) :=
  ideal p A ∧ ideal p B ∧ avail p A x ∧ avail p B x ∧ Sub A B ∧
    Q.r A < Q.r (add x A) ∧ ¬ L.r B < L.r (add x B)

def hits (Q L : Rank α) (p : α → α → Prop) (x : α) (N : Mask α) :=
  ∀ A B, conflict Q L p x A B → ∃ y, N y ∧ B y ∧ ¬ A y

theorem sufficient {N : Mask α} (h : hits Q L p x N)
    {u v : α → Nat} (a : valid p u) (b : valid p v)
    (agree : ∀ y, N y → (u y < u x ↔ v y < v x)) :
    win Q u x → win L v x := by
  intro yes
  apply Classical.byContradiction
  intro no
  let A := fun y => u y < u x ∧ v y < v x
  let B := fun y => v y < v x
  have c : conflict Q L p x A B := by
    refine ⟨fun y z e m => ⟨Nat.lt_trans (a.2 y z e) m.1,Nat.lt_trans (b.2 y z e) m.2⟩,
      fun y z e m => Nat.lt_trans (b.2 y z e) m,
      ⟨fun m => Nat.lt_irrefl _ m.1,fun y e => ⟨a.2 y x e,b.2 y x e⟩⟩,
      ⟨Nat.lt_irrefl _,fun y => b.2 y x⟩, fun _ m => m.2, ?_, no⟩
    exact Rank.smaller (B := fun y => u y < u x) (fun _ m => m.1) yes
  obtain ⟨y,n,m,out⟩ := h A B c
  exact out ⟨(agree y n).mpr m,m⟩

/-- A decoder using only the queried star, even if other pairs are known. -/
def guess (Q : Rank α) (p : α → α → Prop) (x : α) (N : Mask α) (v : α → Nat) :=
  ∃ u, valid p u ∧ (∀ y, N y → (u y < u x ↔ v y < v x)) ∧ win Q u x

theorem sandwich {N : Mask α} (h : hits Q L p x N) {v : α → Nat} (b : valid p v) :
    (win Q v x → guess Q p x N v) ∧ (guess Q p x N v → win L v x) := by
  refine ⟨fun m => ⟨v,b,fun _ _ => Iff.rfl,m⟩,?_⟩
  rintro ⟨u,a,e,m⟩
  exact sufficient h a b e m

def move (A B : Mask α) (x : α) (w : α → Nat) (n k : Nat) (y : α) :=
  if y = x then k else if A y then w y else if B y then n+1+w y else 2*n+2+w y

theorem necessary {w : α → Nat} {n : Nat} (hw : valid p w) (cap : ∀ a, w a < n)
    {A B : Mask α} (c : conflict Q L p x A B) :
    ∃ u v, valid p u ∧ valid p v ∧ win Q u x ∧ ¬win L v x ∧
      ∀ y z, ¬ ((y = x ∧ B z ∧ ¬A z) ∨ (z = x ∧ B y ∧ ¬A y)) →
        (u y < u z ↔ v y < v z) := by
  obtain ⟨ia,ib,ax,bx,sub,yes,no⟩ := c
  have ok (k : Nat) (e : k = n ∨ k = 2*n+1) : valid p (move A B x w n k) := by
    unfold ideal at ia ib
    unfold avail at ax bx
    unfold Sub at sub
    unfold valid move at *
    constructor <;> intro y z <;> grind
  refine ⟨_,_,ok n (.inl rfl),ok (2*n+1) (.inr rfl),?_⟩
  have lo : (fun z => move A B x w n n z < move A B x w n n x) = A := by
    funext z
    have := cap z
    unfold move
    grind [avail]
  have hi : (fun z => move A B x w n (2*n+1) z < move A B x w n (2*n+1) x) = B := by
    funext z
    have := cap z
    unfold move
    grind [Sub,avail]
  unfold win
  dsimp only
  rw [lo,hi]
  refine ⟨yes,no,?_⟩
  intro y z skip
  have := cap y
  have := cap z
  unfold move
  grind

end
end LinearMatroid.GapQueries

namespace LinearMatroid.GapQueries
open SwapComponents
variable {α : Type} {Q L : Rank α} {x : α}

/-- Without prior comparisons, it suffices to test all spanning sets
against all complements of nonspanning sets. Minimal witnesses give
the circuit-cocircuit version. -/
theorem cross (N : Mask α) :
    hits Q L (fun _ _ => False) x N ↔
    ∀ C D : Mask α, ¬ C x → D x →
      (¬ L.r C < L.r (add x C)) →
      Q.r (fun y => ¬ D y) < Q.r (add x (fun y => ¬ D y)) →
      ∃ y, N y ∧ C y ∧ D y := by
  constructor
  · intro h C D out mem loss gain
    let A := fun y => C y ∧ ¬ D y
    have sub : Sub A (fun y => ¬D y) := fun _ e => e.2
    obtain ⟨y,n,c,a⟩ := h A C ⟨by simp [ideal],by simp [ideal],
      ⟨fun e => out e.1,by simp⟩,⟨out,by simp⟩,fun _ e => e.1,
      Rank.smaller sub gain,loss⟩
    exact ⟨y,n,c,Classical.byContradiction (fun nd => a ⟨c,nd⟩)⟩
  · intro h A B e
    obtain ⟨_,_,a,b,_,gain,loss⟩ := e
    exact h B (fun y => ¬ A y) b.1 a.1 loss
      (by simpa using gain)

/-- The two sparse auxiliary ranks telescope to the endpoint gap.
The mask P spans Q and is independent in L. -/
theorem gap {p q l : Nat} (span : q ≤ p) (indep : p ≤ l) :
    p-q + (l-p) = l-q := by omega

/-- With sampling rate one third, scale all sizes by a common denominator.
The sample and residual volumes contract if the sum of these two
fractions and the external fraction is small enough. -/
theorem contract {n u d sample residual units : Nat}
    (small : 6*u ≤ n) (conn : d ≤ u)
    (first : 3*sample ≤ units*(n-u))
    (last : residual ≤ units*(u+3*d)) :
    18*(sample+residual) ≤ 17*(units*n) := by
  have h := Nat.mul_le_mul_left units (show 6*(n-u + 3*(u+3*d)) ≤ 17*n by omega)
  rw [Nat.mul_left_comm units 6,Nat.mul_add units,Nat.mul_left_comm units 3,Nat.mul_left_comm units 17] at h
  omega

end LinearMatroid.GapQueries

namespace LinearMatroid.GapQueries

/-- With half sampling, every unit of covered volume above four
times the gap pays for half a unit of recursive savings. -/
theorem saving {n covered d sample residual units : Nat}
    (sub : covered ≤ n)
    (first : 2*sample ≤ units*covered)
    (last : residual ≤ units*(n-covered+2*d)) :
    2*(sample+residual) + units*covered ≤ 2*(units*n) + 4*(units*d) := by
  rw [Nat.mul_add,Nat.mul_left_comm units 2] at last
  have h := congrArg (fun z => units*z) (Nat.sub_add_cancel sub)
  simp only [Nat.mul_add] at h
  omega

end LinearMatroid.GapQueries
