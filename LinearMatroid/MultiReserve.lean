import LinearMatroid.TimedPaths

/-! Book a whole set on each retained path. A skipped live test costs
one unit of rank in the union of all booked sets. -/
namespace LinearMatroid.MultiReserve
open Freeze ScanCredit DotLayers TimedPaths
variable {α : Type} (M : Rank α) (D : Mask α) (L : α → Mask α)

/-- Traverse tail first. A retained path avoids the whole closure of
its prefix and all later bookings. A skipped test is already spanned. -/
inductive Pack (pick : α → α → Mask α → Mask α → Mask α) :
    List (Mask α × α) → Mask α → Nat → Prop
  | nil : Pack pick [] (fun _ => False) 0
  | skip {T x l R n}
      (tail : Pack pick l R n)
      (flat : M.r (add x (join T R)) ≤ M.r (join T R)) :
      Pack pick ((T,x)::l) R n
  | keep {T x l R n y V}
      (tail : Pack pick l R n) (path : Walk D L x y V)
      (free : ∀ z, V z → ¬join T R z)
      (live : ∀ z, V z → M.r (join T R) < M.r (add z (join T R))) :
      Pack pick ((T,x)::l) (join R (pick x y V R)) (n+1)

variable (xs : List α) (full : ∀ a, a ∈ xs)
include xs full

/-- The booking rule can depend on the path and on the entire reserved set.
It only needs to add at least one fresh vertex of the current path. -/
theorem pack (q : α → Nat)
    (loss : ∀ a, D a → M.r (add a (L a)) ≤ M.r (L a))
    (early : ∀ a, D a → ∀ z, L a z → q z < q a)
    (pick : α → α → Mask α → Mask α → Mask α)
    (hit : ∀ x y V R, Walk D L x y V → ∃ z, V z ∧ pick x y V R z)
    {S l} (h : Chain S l)
    (live : ∀ a ∈ l, M.r a.1 < M.r (add a.2 a.1)) :
    ∃ R n, Pack M D L pick l R n ∧ l.length ≤ gap M R S := by
  induction h with
  | nil => exact ⟨_,_,.nil,Nat.zero_le _⟩
  | @cons S T l x st _ ih =>
    obtain ⟨R,n,b,ge⟩ := ih (fun a ha => live a (by simp [ha]))
    have eq : join (add x T) R = add x (join T R) := by
      funext a; simp [join,add,or_assoc]
    have geT := anti (M := M) xs full R (show Sub T (add x T) from fun _ => Or.inr)
    by_cases inc : M.r (join T R) < M.r (add x (join T R))
    · obtain ⟨y,V,path,op⟩ := descend M D L xs full q loss early _ _ inc
      have free (z) (hz : V z) (mem : join T R z) : False := by
        have e := op z hz
        rw [show add z (join T R) = join T R by funext a; simp only [add]; grind] at e
        omega
      refine ⟨_,_,.keep b path free op,?_⟩
      obtain ⟨z,hz,take⟩ := hit x y V R path
      have up := op z hz
      have sub : Sub (add z (join T R)) (join T (join R (pick x y V R))) := by
        intro a ha
        rcases ha with rfl|h
        · exact .inr (.inr take)
        exact h.imp_right Or.inl
      have := HiddenHierarchy.mono M xs full sub
      have := anti (M := M) xs full (join R (pick x y V R)) st
      have := HiddenHierarchy.mono M xs full (show Sub T (join T R) from fun _ => Or.inl)
      unfold gap at *
      rw [List.length_cons]
      omega
    · refine ⟨_,_,.skip b (Nat.le_of_not_gt inc),?_⟩
      have := anti (M := M) xs full R st
      have := HiddenHierarchy.mono M xs full
        (show Sub (add x T) (join (add x T) R) from fun _ => Or.inl)
      have := live (T,x) (by simp)
      simp only [gap,eq,List.length_cons] at *
      omega

theorem cap (pick : α → α → Mask α → Mask α → Mask α)
    {S : Mask α} (b : Nat) (price : ∀ x y V R, Walk D L x y V →
      gap M (pick x y V R) S ≤ b)
    {l R n} (h : Pack M D L pick l R n) :
    gap M R S ≤ b*n := by
  induction h with
  | nil =>
    rw [gap,show join S (fun _ => False) = S by funext a; simp [join]]
    omega
  | skip _ _ ih => exact ih
  | @keep T x l R n y V _ path _ _ ih =>
    have := anti (M := M) xs full (pick x y V R)
      (show Sub S (join S R) from fun _ => Or.inl)
    have := price x y V R path
    unfold gap at *
    rw [show join S (join R (pick x y V R)) = join (join S R) (pick x y V R) by
      funext a; simp [join,or_assoc], Nat.mul_succ]
    omega

/-- Simultaneously protect a selected vertex and the endpoint. -/
theorem two (q : α → Nat)
    (loss : ∀ a, D a → M.r (add a (L a)) ≤ M.r (L a))
    (early : ∀ a, D a → ∀ z, L a z → q z < q a)
    (choose : α → α → Mask α → Mask α → α)
    (sel : ∀ x y V R, Walk D L x y V → V (choose x y V R))
    {S l} (h : Chain S l)
    (live : ∀ a ∈ l, M.r a.1 < M.r (add a.2 a.1)) :
    ∃ R n, Pack M D L (fun x y V A z => z = choose x y V A ∨ z = y) l R n ∧
      l.length ≤ gap M R S ∧ gap M R S ≤ 2*n := by
  let pick := fun x y V A z => z = choose x y V A ∨ z = y
  obtain ⟨R,n,b,lo⟩ := pack M D L xs full q loss early pick
    (fun x y V A w => ⟨_,sel x y V A w,.inl rfl⟩) h live
  refine ⟨R,n,b,lo,cap M D L xs full pick 2 ?_ b⟩
  intro x y V A _
  have := M.step y S
  have := M.step (choose x y V A) (add y S)
  rw [gap,show join S (pick x y V A) = add (choose x y V A) (add y S) by
    funext z; simp only [join,add,pick]; grind]
  omega

theorem whole (q : α → Nat)
    (loss : ∀ a, D a → M.r (add a (L a)) ≤ M.r (L a))
    (early : ∀ a, D a → ∀ z, L a z → q z < q a)
    {S l} (h : Chain S l)
    (live : ∀ a ∈ l, M.r a.1 < M.r (add a.2 a.1)) :
    ∃ R n, Pack M D L (fun _ _ V _ => V) l R n ∧ l.length ≤ gap M R S :=
  pack M D L xs full q loss early _ (fun x _ _ _ w => ⟨x,(ends D L w).1,(ends D L w).1⟩) h live

end LinearMatroid.MultiReserve
