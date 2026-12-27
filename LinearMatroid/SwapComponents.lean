import LinearMatroid.IdealExtension

/-! Integrate projected greedy increments on comparison ideals.
The list is one fixed reverse linear extension. -/
namespace LinearMatroid.SwapComponents
open Classical
noncomputable section
variable {α : Type}

def ideal (p : α → α → Prop) (S : Mask α) := ∀ a b, p a b → S b → S a
def avail (p : α → α → Prop) (S : Mask α) (x : α) :=
  ¬ S x ∧ ∀ a, p a x → S a
def erase (S : Mask α) (x : α) : Mask α := fun y => S y ∧ y ≠ x
def jump (M : Rank α) (B : Mask α) (S : Mask α) (x : α) :=
  if B x then M.r (add x S) - M.r S else 0
def edge (M : Rank α) (p : α → α → Prop) (x y : α) :=
  x ≠ y ∧ ∃ S, ideal p S ∧ avail p S x ∧ avail p S y ∧
    M.r (add x S) + M.r (add y S) > M.r S + M.r (add x (add y S))
def closed (M : Rank α) (p : α → α → Prop) (B : Mask α) :=
  ∀ x y, edge M p x y → (B x ↔ B y)
def order (p : α → α → Prop) (xs : List α) :=
  xs.Pairwise (fun x y => ¬ p x y)
def integrate (w : Mask α → α → Nat) : List α → Mask α → Nat
  | [], _ => 0
  | y::ys, A => integrate w ys (erase A y) +
      if A y then w (erase A y) y else 0

abbrev value (M : Rank α) (B : Mask α) := integrate (jump M B)

variable {M : Rank α} {B : Mask α} {p : α → α → Prop}

theorem diamond (hc : closed M p B) {S : Mask α} (hi : ideal p S)
    {x y : α} (hx : avail p S x) (hy : avail p S y) (ne : x ≠ y) :
    jump M B S x + jump M B (add x S) y =
    jump M B S y + jump M B (add y S) x := by
  have comm : add y (add x S) = add x (add y S) := by
    funext z; simp [add,or_left_comm]
  have a := M.step x S
  have b := M.step y S
  have c := M.step x (add y S)
  have d := M.step y (add x S)
  rw [comm] at d
  have sub := M.diminish x S (add y S) (fun _ h => Or.inr h)
  by_cases e : edge M p x y
  · simp only [jump,comm,hc x y e]
    split <;> omega
  · have := mt (fun h => (show edge M p x y from ⟨ne,S,hi,hx,hy,h⟩)) e
    simp only [jump,comm]
    split <;> split <;> omega

theorem peel {S : Mask α} (hi : ideal p S) {y : α}
    (maxi : ∀ z, S z → z ≠ y → ¬ p y z) : ideal p (erase S y) := by
  unfold ideal erase at *
  grind

theorem integrateStep (w : Mask α → α → Nat)
    (square : ∀ {S}, ideal p S → ∀ {x y}, avail p S x → avail p S y → x ≠ y →
      w S x + w (add x S) y = w S y + w (add y S) x)
    (irr : ∀ x, ¬ p x x)
    (xs : List α) (ord : order p xs) (A : Mask α) (hi : ideal p A)
    (inside : ∀ a, A a → a ∈ xs) (x : α) (mem : x ∈ xs) (hx : avail p A x) :
    integrate w xs (add x A) = integrate w xs A + w A x := by
  induction xs generalizing A with
  | nil => simp at mem
  | cons y ys ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    by_cases he : x = y
    · subst y
      have a : erase A x = A := by funext z; unfold erase; unfold avail at hx; grind
      have b : erase (add x A) x = A := by
        funext z; unfold erase add; unfold avail at hx; grind
      simp [integrate,a,b,hx.1,show add x A x from Or.inl rfl]
    have m : x ∈ ys := (List.mem_cons.mp mem).resolve_left he
    have sub : ∀ z, erase A y z → z ∈ ys := by
      intro z h
      exact (List.mem_cons.mp (inside z h.1)).resolve_left h.2
    have ip := peel hi (y:=y) (fun z h n => first z (sub z ⟨h,n⟩))
    have v : avail p (erase A y) x :=
      ⟨fun h => hx.1 h.1, fun z h => ⟨hx.2 z h, fun e => first x m (e ▸ h)⟩⟩
    have eq : erase (add x A) y = add x (erase A y) := by
      funext z; unfold erase add; grind
    rw [integrate,integrate,eq,ih tail _ ip sub m v]
    by_cases yes : A y
    · have vy : avail p (erase A y) y :=
        ⟨fun h => h.2 rfl,fun a h => ⟨hi a y h yes,fun e => irr y (e ▸ h)⟩⟩
      have t := square ip v vy he
      have r : add y (erase A y) = A := by funext z; unfold add erase; grind
      rw [r] at t
      simp only [yes,show add x A y from Or.inr yes,ite_true]
      omega
    · have r : erase A y = A := by funext z; unfold erase; grind
      have neg : ¬add x A y := by unfold add; grind
      simp [neg,yes,r]

theorem increment (hc : closed M p B) (irr : ∀ x, ¬ p x x)
    (xs : List α) (ord : order p xs) (A : Mask α) (hi : ideal p A)
    (inside : ∀ a, A a → a ∈ xs) (x : α) (mem : x ∈ xs) (hx : avail p A x) :
    value M B xs (add x A) = value M B xs A + jump M B A x :=
  integrateStep _ (fun {_} hi {_ _} hx hy ne => diamond hc hi hx hy ne) irr xs ord A hi inside x mem hx

def cup (A J : Mask α) : Mask α := fun y => A y ∨ J y
def cap (A J : Mask α) : Mask α := fun y => A y ∧ J y

theorem idealsCup {A J : Mask α} (a : ideal p A) (j : ideal p J) :
    ideal p (cup A J) := by unfold ideal cup at *; grind

theorem idealsCap {A J : Mask α} (a : ideal p A) (j : ideal p J) :
    ideal p (cap A J) := by unfold ideal cap at *; grind

theorem bounds (irr : ∀ x, ¬ p x x) (f : Mask α → Nat)
    (inc : ∀ S, ideal p S → ∀ x, avail p S x →
      f (add x S) = f S + jump M B S x)
    (xs : List α) (ord : order p xs) (A J : Mask α)
    (ai : ideal p A) (ji : ideal p J)
    (inside : ∀ y, A y → ¬ J y → y ∈ xs) :
    f (cup A J) + f (cap A J) ≤ f A + f J ∧
    f A ≤ f (cap A J) + sizeOfMask (fun y => A y ∧ B y ∧ ¬ J y) xs ∧
    f (cap A J) ≤ f A := by
  induction xs generalizing A with
  | nil =>
    have sub : ∀ y, A y → J y := by simp at inside; exact inside
    have a : cup A J = J := by funext z; unfold cup; grind
    have b : cap A J = A := by funext z; unfold cap; grind
    simp [a,b,sizeOfMask,tally,Nat.add_comm]
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    by_cases diff : A x ∧ ¬J x
    · let D := erase A x
      have maxi (z : α) (hz : A z) (ne : z ≠ x) : ¬ p x z := by
        intro h
        have out : ¬J z := fun t => diff.2 (ji x z h t)
        exact first z ((List.mem_cons.mp (inside z hz out)).resolve_left ne) h
      have di : ideal p D := peel ai maxi
      have av : avail p D x :=
        ⟨fun h => h.2 rfl,fun z h => ⟨ai z x h diff.1, fun e => irr x (e ▸ h)⟩⟩
      have av' : avail p (cup D J) x :=
        ⟨fun h => h.elim av.1 diff.2,fun z h => Or.inl (av.2 z h)⟩
      have h := ih tail D di (fun z h n =>
        (List.mem_cons.mp (inside z h.1 n)).resolve_left h.2)
      have a := inc D di x av
      have b := inc (cup D J) (idealsCup di ji) x av'
      rw [show add x D = A by funext z; unfold D erase add; grind] at a
      rw [show add x (cup D J) = cup A J by funext z; unfold cup D erase add; grind] at b
      rw [show cap A J = cap D J by funext z; unfold cap D erase; grind]
      have r := M.diminish x D (cup D J) (fun _ u => Or.inl u)
      have s := M.step x D
      have l := M.step x (cup D J)
      have le : sizeOfMask (fun y => D y ∧ B y ∧ ¬J y) xs ≤
          sizeOfMask (fun y => A y ∧ B y ∧ ¬J y) xs := by
        clear h
        suffices t : ∀ ys, sizeOfMask (fun y => D y ∧ B y ∧ ¬J y) ys ≤
            sizeOfMask (fun y => A y ∧ B y ∧ ¬J y) ys from t xs
        intro ys
        induction ys with
        | nil => simp [sizeOfMask,tally]
        | cons y ys ih =>
          simp only [sizeOfMask,tally] at *
          have d : D y → A y := fun h => h.1
          grind
      simp only [sizeOfMask,tally] at le h ⊢
      by_cases u : B x <;> simp [jump,u,diff.1,diff.2] at a b ⊢ <;> omega
    · have h := ih tail A ai (fun z hz n =>
        (List.mem_cons.mp (inside z hz n)).resolve_left (by grind))
      simp only [sizeOfMask,tally] at h ⊢
      omega

/-- For each union B of exchange components there is a matroid supported
on B. For every possible greedy prefix A and next label x in B its rank
test on the local prefix agrees with the original test. The last two
conjuncts specify the exact computation by minimising over ideals. -/
theorem decompose (hc : closed M p B) (irr : ∀ x, ¬ p x x)
    (xs : List α) (ord : order p xs) (nd : xs.Nodup) (full : ∀ x, x ∈ xs) :
    ∃ N : Rank α,
    (∀ A, N.r A = N.r (cap A B)) ∧
    (∀ A, ideal p A → ∀ x, avail p A x → B x →
      (N.r (cap A B) < N.r (add x (cap A B)) ↔ M.r A < M.r (add x A))) ∧
    (∀ A J, ideal p J → N.r A ≤ value M B xs J +
      sizeOfMask (fun y => A y ∧ B y ∧ ¬ J y) xs) ∧
    (∀ A, ∃ J, ideal p J ∧ N.r A = value M B xs J +
      sizeOfMask (fun y => A y ∧ B y ∧ ¬ J y) xs) := by
  let f := value M B xs
  have inc (A) (a : ideal p A) (x) (h : avail p A x) :
      f (add x A) = f A + jump M B A x :=
    increment hc irr xs ord A a (fun y _ => full y) x (full x) h
  have bds (A J) (a : ideal p A) (j : ideal p J) :=
    bounds irr f inc xs ord A J a j (fun y _ _ => full y)
  have zero : f (fun _ => False) = 0 := by
    suffices h : ∀ ys, value M B ys (fun _ => False) = 0 from h xs
    intro ys
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      unfold value at *
      rw [integrate,show erase (fun _ => False) x = (fun _ => False) by
          funext z; simp [erase]]
      simp [ih]
  have lip (A J) (a : ideal p A) (j : ideal p J) :
      f A ≤ f J + sizeOfMask (fun y => A y ∧ B y ∧ ¬ J y) xs := by
    have h := (bds A J a j).2.1
    have m := (bds J A j a).2.2
    rw [show cap J A = cap A J by funext y; simp [cap,and_comm]] at m
    omega
  obtain ⟨N,agree,supp,le,attain⟩ := IdealExtension.extend (ideal p) f xs B nd
    (by unfold ideal; simp) (fun _ _ a j => idealsCup a j)
    (fun _ _ a j => idealsCap a j) zero (fun A J a j => (bds A J a j).1) lip
  refine ⟨N,supp,?_,le,attain⟩
  intro A a x h bx
  have ai : ideal p (add x A) := by
    unfold ideal add at *
    unfold avail at h
    grind
  have s : N.r (add x A) = N.r (add x (cap A B)) := by
    rw [supp (add x A)]
    congr 1
    funext y
    unfold add cap
    grind
  change N.r (fun y => A y ∧ B y) < _ ↔ _
  rw [← supp A,← s,agree A a,agree _ ai,inc _ a _ h]
  simp only [jump,bx,ite_true]
  omega

end
end LinearMatroid.SwapComponents
