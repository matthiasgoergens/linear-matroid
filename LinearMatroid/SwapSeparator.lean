import LinearMatroid.SwapQueries

/-! A comparison ideal separates swap components precisely when it
forms a modular pair with every comparison ideal. -/
namespace LinearMatroid.SwapComponents
variable {α : Type} {M : Rank α} {B : Mask α} {p : α → α → Prop}

/-- Inductively remove maximal elements outside B. The marginal in
the union with B is unchanged because no edge crosses the cut. -/
private theorem modularStep (hc : closed M p B) (bi : ideal p B)
    (irr : ∀ x, ¬ p x x) (xs : List α) (ord : order p xs) (full : ∀ x, x ∈ xs)
    (ys : List α) (yo : order p ys) (J : Mask α) (ji : ideal p J)
    (inside : ∀ x, J x → ¬ B x → x ∈ ys) :
    M.r B + M.r J = M.r (cup B J) + M.r (cap B J) := by
  induction ys generalizing J with
  | nil =>
    have sub : ∀ y, J y → B y := by simp at inside; exact inside
    rw [show cup B J = B by funext y; unfold cup; grind,
        show cap B J = J by funext y; unfold cap; grind]
  | cons x ys ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp yo
    by_cases diff : J x ∧ ¬ B x
    · let D := erase J x
      have maxi (y : α) (hy : J y) (ne : y ≠ x) : ¬ p x y := by
        intro h
        have out : ¬ B y := fun t => diff.2 (bi x y h t)
        exact first y ((List.mem_cons.mp (inside y hy out)).resolve_left ne) h
      have di : ideal p D := peel ji maxi
      have xd : avail p D x :=
        ⟨fun h => h.2 rfl, fun y h => ⟨ji y x h diff.1,fun e => irr x (e ▸ h)⟩⟩
      have xb : avail p (cup B D) x :=
        ⟨fun h => h.elim diff.2 xd.1,fun y h => Or.inr (xd.2 y h)⟩
      have step := trim (M := M) irr xs ord x (cup B D) D
        (idealsCup bi di) xb di xd (fun _ h => Or.inr h)
        (fun y _ _ => full y)
        (fun y h n e => diff.2 ((hc x y e).mpr (h.resolve_right n)))
      have eq := ih tail D di (fun y h n =>
        (List.mem_cons.mp (inside y h.1 n)).resolve_left h.2)
      have s := (M.step x D).1
      have t := (M.step x (cup B D)).1
      have a : add x D = J := by funext z; unfold D erase add; grind
      have b : add x (cup B D) = cup B J := by
        funext z; unfold D erase add cup; grind
      have c : cap B J = cap B D := by funext z; unfold D erase cap; grind
      rw [a,b] at step
      rw [a] at s
      rw [b] at t
      rw [c]
      omega
    · exact ih tail J ji (fun y h n =>
        (List.mem_cons.mp (inside y h n)).resolve_left (by grind))

private theorem addIdeal {S : Mask α} {x : α} (si : ideal p S) (a : avail p S x) :
    ideal p (add x S) := by
  unfold ideal avail add at *
  grind

/-- On the four ideals of an available diamond a modular identity
forces zero mixed difference whenever just one label belongs to B. -/
theorem modular_closed (h : ∀ J, ideal p J →
    M.r B + M.r J = M.r (cup B J) + M.r (cap B J)) :
    closed M p B := by
  intro x y e
  obtain ⟨_,S,i,a,b,strict⟩ := e
  have u := h S i
  have v := h (add x S) (addIdeal i a)
  have w := h (add y S) (addIdeal i b)
  have z := h (add x (add y S)) (by
    rw [show add x (add y S) = cup (add x S) (add y S) by
      funext t; unfold add cup; grind]
    exact idealsCup (addIdeal i a) (addIdeal i b))
  constructor
  · intro bx
    apply Classical.byContradiction
    intro by'
    rw [show cup B (add x S) = cup B S by funext t; unfold cup add; grind] at v
    rw [show cap B (add y S) = cap B S by funext t; unfold cap add; grind] at w
    rw [show cup B (add x (add y S)) = cup B (add y S) by
          funext t; unfold cup add; grind,
        show cap B (add x (add y S)) = cap B (add x S) by
          funext t; unfold cap add; grind] at z
    omega
  · intro by'
    apply Classical.byContradiction
    intro bx
    rw [show cap B (add x S) = cap B S by funext t; unfold cap add; grind] at v
    rw [show cup B (add y S) = cup B S by funext t; unfold cup add; grind] at w
    rw [show cap B (add x (add y S)) = cap B (add y S) by
          funext t; unfold cap add; grind,
        show cup B (add x (add y S)) = cup B (add x S) by
          funext t; unfold cup add; grind] at z
    omega

theorem closed_iff_modular (M : Rank α) (bi : ideal p B)
    (irr : ∀ x, ¬ p x x) (xs : List α) (ord : order p xs) (full : ∀ x, x ∈ xs) :
    closed M p B ↔ ∀ J, ideal p J →
      M.r B + M.r J = M.r (cup B J) + M.r (cap B J) :=
  ⟨fun hc J ji => modularStep hc bi irr xs ord full xs ord J ji (fun x _ _ => full x),
    modular_closed⟩

end LinearMatroid.SwapComponents
