import LinearMatroid.CliquePeel
import LinearMatroid.SwapLink

/-! One-sided certificates anchored at any undecided label. -/
namespace LinearMatroid.MixedPeel
open Classical SwapComponents CliquePeel SwapLink
variable {α : Type} {M : Rank α} {p q : α → α → Prop} {x y : α} {S T : Mask α}

def rivals (p : α → α → Prop) (x : α) (S : Mask α) : Mask α :=
  fun y => top p (add x S) y ∧ y ≠ x

structure Witness (M : Rank α) (p : α → α → Prop) (x : α) (S T : Mask α) : Prop where
  down : ideal p S
  ready : avail p S x
  lose : ¬wins M x S
  maximal : Sub T (rivals p x S)
  pivotal : ∀ y, T y → wins M x (erase S y)

theorem omitRival (i : ideal p S) (a : avail p S x) (r : rivals p x S y) :
    ideal p (erase S y) ∧ avail p (erase S y) x ∧ avail p (erase S y) y := by
  have sy := r.1.1.resolve_left r.2
  have ty : top p S y := ⟨sy,fun z u => r.1.2 z (.inr u)⟩
  exact ⟨remove i ty,⟨fun v => a.1 v.1,fun z e => ⟨a.2 z e,fun eq =>
    r.1.2 x (.inl rfl) (eq ▸ e)⟩⟩,⟨fun u => u.2 rfl,fun z e =>
    ⟨i z y e sy,fun eq => ty.2 y sy (eq ▸ e)⟩⟩⟩

theorem minimal (i : ideal p S) (a : avail p S x) (l : ¬wins M x S)
    (small : ∀ D, ideal p D → avail p D x → Sub D S →
      (∃ z, S z ∧ ¬D z) → wins M x D) :
    Witness M p x S (rivals p x S) := by
  refine ⟨i,a,l,fun _ h => h,?_⟩
  intro y r
  obtain ⟨d,b,c⟩ := omitRival i a r
  exact small _ d b (fun _ u => u.1) ⟨y,r.1.1.resolve_left r.2,c.1⟩

theorem partner (f : Witness M p x S T) (t : T y) : edge M p x y := by
  have r := f.maximal y t
  obtain ⟨d,a,b⟩ := omitRival f.down f.ready r
  exact dropEdge d a b r.2.symm (f.pivotal y t)
    (by rw [restore (r.1.1.resolve_left r.2)]; exact f.lose)

theorem reject (f : Witness M p x S T) (t : add x T y)
    (before : Mask α) (sub : Sub (erase (add x S) y) before) :
    ¬wins M y before := by
  intro w
  have u : wins M y (erase (add x S) y) := Rank.smaller sub w
  rcases t with rfl | t
  · have e : erase (add y S) y = S := by
      have := f.ready.1
      funext z; unfold erase add; grind
    rw [e] at u
    exact f.lose u
  · obtain ⟨h,n⟩ := f.maximal y t
    have sy := h.1.resolve_left n
    have e : erase (add x S) y = add x (erase S y) := by
      funext z; unfold erase add; grind
    unfold wins at u
    rw [restore h.1,e] at u
    have l := f.lose
    have a := f.pivotal y t
    have b := M.step y (erase S y)
    rw [restore sy] at b
    unfold wins at l a
    omega

/-- q contains only the extra comparisons. Each rival must be the
cheaper endpoint of at least one of them inside the prefix plus x. -/
theorem need (f : Witness M p x S T) (i : ideal q S) (a : avail q S x)
    (cert : ∀ D, ideal p D → avail p D x → ideal q D → avail q D x → ¬wins M x D)
    (t : T y) : ∃ z, add x S z ∧ q y z := by
  apply Classical.byContradiction
  intro no
  have r := f.maximal y t
  have k : rivals q x S y := ⟨⟨r.1.1,fun z u e => no ⟨z,u,e⟩⟩,r.2⟩
  obtain ⟨d,b,_⟩ := omitRival f.down f.ready r
  obtain ⟨e,c,_⟩ := omitRival i a k
  exact cert _ d b e c (f.pivotal y t)

theorem charge {cost : α → Nat} {live : List α} (anchor settled : α)
    (mem : settled ∈ live) (least : ∀ a ∈ live, cost anchor ≤ cost a)
    (bill rest : Nat) (b : bill ≤ cost anchor)
    (r : rest ≤ ((live.erase settled).map cost).sum) :
    bill + rest ≤ (live.map cost).sum := by
  have eq := List.perm_cons_erase mem
  have same (u v : List Nat) (perm : u.Perm v) : u.sum = v.sum := by
    induction perm <;> simp_all [Nat.add_left_comm]
  have z := same _ _ (eq.map cost)
  simp only [List.map_cons,List.sum_cons] at z
  have := least settled mem
  omega

/-- Every rival is essential even after any other rivals are removed. -/
theorem independent (f : Witness M p x S T) (ys : List α) (nd : ys.Nodup)
    (sub : ∀ y ∈ ys, T y) : M.r (strip S ys) + ys.length = M.r S := by
  induction ys with
  | nil => rw [show strip S [] = S by funext u; simp [strip]]; simp
  | cons y ys ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    have t := sub y (by simp)
    have r := f.maximal y t
    have sy := r.1.1.resolve_left r.2
    have u := M.step y (add x (erase S y))
    have e : add y (add x (erase S y)) = add x S := by
      rw [show add y (add x (erase S y)) = add x (add y (erase S y)) by
        funext z; simp [add,or_left_comm], restore sy]
    rw [e] at u
    have l := f.lose
    have a := f.pivotal y t
    unfold wins at l a
    have w : M.r (erase S y) < M.r (add y (erase S y)) := by rw [restore sy]; omega
    have inc : Sub (strip S (y::ys)) (erase S y) := by
      intro z v; exact ⟨v.1,fun h => v.2 (by simp [h])⟩
    have step := M.step y (strip S (y::ys))
    have rise := Rank.smaller inc w
    have eq : add y (strip S (y::ys)) = strip S ys := by
      funext z; simp only [add,strip,List.mem_cons]; grind
    rw [eq] at step rise
    have tail := ih d (fun z m => sub z (by simp [m]))
    rw [List.length_cons]
    omega

theorem retained (f : Witness M p x S T) (ys : List α) (ne : ys ≠ [])
    (sub : ∀ y ∈ ys, T y) : wins M x (strip S ys) := by
  obtain ⟨y,m⟩ := List.exists_mem_of_ne_nil ys ne
  exact Rank.smaller (fun z v => ⟨v.1,fun h => v.2 (h.symm ▸ m)⟩) (f.pivotal y (sub y m))

/-- If a losing prefix shrinks, no pivotal rival can disappear. -/
theorem persist (f : Witness M p x S T) {D : Mask α} (s : Sub D S)
    (l : ¬wins M x D) : Sub T (rivals p x D) := by
  intro v t
  obtain ⟨h,n⟩ := f.maximal v t
  have m : D v := by
    apply Classical.byContradiction
    intro a
    exact l (Rank.smaller (fun z b => ⟨s z b,fun e => a (e ▸ b)⟩) (f.pivotal v t))
  exact ⟨⟨.inr m,fun z u => h.2 z (u.imp_right (s z))⟩,n⟩

end LinearMatroid.MixedPeel
