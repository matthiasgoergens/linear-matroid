import LinearMatroid.Cover

/-! A binary tree of upper quotas after dropping quotient loops.
L is the identity side and C y the fundamental circuit of outside label y. -/
namespace LinearMatroid.BranchBarrier
open Classical
noncomputable section
variable {α : Type}

inductive Tree (α : Type) where
  | leaf (x : α)
  | join (q : Nat) (l r : Tree α)
open Tree

def labels : Tree α → List α
  | leaf x => [x]
  | join _ l r => labels l ++ labels r

def rank : Tree α → Mask α → Nat
  | leaf x, X => if X x then 1 else 0
  | join q l r, X => min q (rank l X + rank r X)

def full : Mask α := fun _ => True
def dropOne (X : Mask α) (x : α) : Mask α := fun y => X y ∧ y ≠ x
def lone (x : α) : Mask α := fun y => y = x
def num (L : Mask α) (t : Tree α) := ((labels t).filter (fun x => decide (L x))).length

theorem mono (t : Tree α) {X Y : Mask α} (h : ∀ x ∈ labels t, X x → Y x) :
    rank t X ≤ rank t Y := by
  induction t with
  | leaf x =>
    have := h x (by simp [labels])
    simp only [rank]
    split <;> split <;> simp_all
  | join q l r a b =>
    have := a (fun x m => h x (by simp [labels,m]))
    have := b (fun x m => h x (by simp [labels,m]))
    simp only [rank]
    omega

theorem bound (t : Tree α) (X : Mask α) : rank t X ≤ num X t := by
  induction t with
  | leaf x => by_cases h : X x <;> simp [num,rank,labels,h]
  | join q l r a b =>
    unfold num at *
    simp only [labels,List.filter_append,List.length_append,rank]
    omega

def live (t : Tree α) := ∀ x ∈ labels t, 0 < rank t (lone x)

theorem absent (t : Tree α) {X : Mask α} (h : ∀ x ∈ labels t, ¬ X x) :
    rank t X = 0 := by
  induction t with
  | leaf x => simp [rank,h x (by simp [labels])]
  | join q l r a b =>
    simp [rank,a (fun x m => h x (by simp [labels,m])),b (fun x m => h x (by simp [labels,m]))]

theorem childLive {l r : Tree α} {q : Nat} (h : live (join q l r))
    (nd : (labels (join q l r)).Nodup) : live l ∧ live r := by
  simp only [labels] at nd
  have sep := (List.nodup_append.mp nd).2.2
  constructor
  · intro x hx
    have a := h x (by simp [labels,hx])
    have z : rank r (lone x) = 0 := absent r (fun y m e => sep x hx y m (Eq.symm e))
    simp only [rank,z] at a
    omega
  · intro x hx
    have a := h x (by simp [labels,hx])
    have z : rank l (lone x) = 0 := absent l (fun y m e => sep y m x hx e)
    simp only [rank,z] at a
    omega

variable (L : Mask α) (C : α → Mask α)

def checks (t : Tree α) := ∀ y, ¬ L y → ∀ x, C y x →
    rank t (C y) ≤ rank t (dropOne (C y) x)

theorem children {d q : Nat} {l r : Tree α} (high : d < q)
    (small : ∀ y, ¬ L y → num (C y) (join q l r) ≤ d+1)
    (ok : checks L C (join q l r)) : checks L C l ∧ checks L C r := by
  have both : ∀ y, ¬ L y → ∀ x, C y x →
      rank l (C y) ≤ rank l (dropOne (C y) x) ∧
      rank r (C y) ≤ rank r (dropOne (C y) x) := by
    intro y hy x hx
    have a := bound l (C y)
    have b := bound r (C y)
    have h := small y hy
    simp only [num,labels,List.filter_append,List.length_append] at a b h
    have e := ok y hy x hx
    simp only [rank] at e
    have := mono l (X:=dropOne (C y) x) (Y:=C y) (fun _ _ i => i.1)
    have := mono r (X:=dropOne (C y) x) (Y:=C y) (fun _ _ i => i.1)
    omega
  exact ⟨fun y h x a => (both y h x a).1, fun y h x a => (both y h x a).2⟩

def fundamental := ∀ y, ¬ L y → C y y ∧ ∀ z, C y z → z = y ∨ L z

theorem diminish (t : Tree α) (X Y : Mask α) (s : Sub X Y) (x : α) (hx : X x) :
    rank t Y + rank t (dropOne X x) ≤ rank t X + rank t (dropOne Y x) := by
  induction t with
  | leaf a =>
    have := s a
    by_cases e : a = x <;> simp [rank,dropOne,e] <;> split <;> omega
  | join q l r a b =>
    have := mono l (X:=X) (Y:=Y) (fun i _ => s i)
    have := mono r (X:=X) (Y:=Y) (fun i _ => s i)
    have := mono l (X:=dropOne X x) (Y:=X) (fun _ _ h => h.1)
    have := mono r (X:=dropOne X x) (Y:=X) (fun _ _ h => h.1)
    have := mono l (X:=dropOne Y x) (Y:=Y) (fun _ _ h => h.1)
    have := mono r (X:=dropOne Y x) (Y:=Y) (fun _ _ h => h.1)
    simp only [rank]
    omega

theorem span (f : fundamental L C) (t : Tree α)
    (ok : checks L C t) : rank t full ≤ num L t := by
  have aux (xs : List α) : rank t (fun x => L x ∨ x ∈ xs) ≤ rank t L := by
    induction xs with
    | nil => simp
    | cons y ys ih =>
      let Y : Mask α := fun x => L x ∨ x ∈ y::ys
      by_cases h : L y
      · exact Nat.le_trans (mono t (fun x _ e => by
          simp only [List.mem_cons] at e
          rcases e with a | rfl | b
          · exact .inl a
          · exact .inl h
          · exact .inr b)) ih
      have sub : Sub (C y) Y := by
        intro z hz
        rcases (f y h).2 z hz with rfl | e
        · exact .inr (by simp)
        · exact .inl e
      have := diminish t (C y) Y sub y (f y h).1
      have := ok y h y (f y h).1
      have a : rank t (dropOne Y y) ≤ rank t (fun x => L x ∨ x ∈ ys) := by
        apply mono
        intro x _ e
        simpa [Y,List.mem_cons,e.2] using e.1
      change rank t Y ≤ _
      omega
  exact Nat.le_trans (mono t (fun x m _ => Or.inr m)) (Nat.le_trans (aux (labels t)) (bound t L))

/-- No tested circuit meets the complement of a flat exactly once. -/
def stopping (T : Mask α) := ∀ y, ¬ L y → ∀ x, C y x → T x →
    ∃ z, C y z ∧ T z ∧ z ≠ x

theorem flat (t : Tree α) (ok : checks L C t) (H : Mask α)
    (closed : ∀ x ∈ labels t, ¬ H x → rank t H < rank t (add x H)) :
    stopping L C (fun x => x ∈ labels t ∧ ¬ H x) := by
  intro y hy x hx tx
  apply Classical.byContradiction
  intro bad
  let Y : Mask α := fun z => H z ∨ C y z
  have a := diminish t (C y) Y (fun _ e => .inr e) x hx
  have b := ok y hy x hx
  have c : rank t (add x H) ≤ rank t Y := by
    apply mono
    intro z _ h
    rcases h with rfl | e
    · exact .inr hx
    · exact .inl e
  have d : rank t (dropOne Y x) ≤ rank t H := by
    apply mono
    intro z m h
    rcases h.1 with e | e
    · exact e
    · exact Classical.byContradiction (fun n => bad ⟨z,e,⟨m,n⟩,h.2⟩)
  have := closed x tx.1 tx.2
  omega

def privateTo (T : Mask α) (y : α) := ¬ L y ∧ ∃ x, T x ∧ L x ∧ C y x ∧
    ∀ z, T z → L z → C y z → z = x

theorem privateInside (f : fundamental L C) {T : Mask α} (s : stopping L C T)
    {y : α} (p : privateTo L C T y) : T y := by
  obtain ⟨hy,x,tx,_,hx,u⟩ := p
  obtain ⟨z,hz,tz,ne⟩ := s y hy x hx tx
  rcases (f y hy).2 z hz with e | l
  · rwa [← e]
  · exact False.elim (ne (u z tz l hz))

theorem hasLeft (f : fundamental L C) {T : Mask α} (s : stopping L C T)
    {x : α} (tx : T x) : ∃ z, T z ∧ L z := by
  by_cases h : L x
  · exact ⟨x,tx,h⟩
  obtain ⟨z,hz,tz,ne⟩ := s x h x (f x h).1 tx
  exact ⟨z,tz,((f x h).2 z hz).resolve_left ne⟩

/-- The graph input needed for the rank bound. Private neighbours of
any a ≤ d² left labels number at least da/2. -/
def expansion (d : Nat) := ∀ t : Tree α, (labels t).Nodup → num L t ≤ d*d →
    (∀ y, privateTo L C (fun x => x ∈ labels t) y → y ∈ labels t) →
    d * num L t ≤ 2 * (labels t).length

theorem block {d : Nat} (f : fundamental L C) (ex : expansion L C d)
    (t : Tree α) (nd : (labels t).Nodup) (alive : live t)
    (ok : checks L C t) (cap : rank t full ≤ d) :
    d * rank t full ≤ 2 * (labels t).length := by
  by_cases h : num L t ≤ d*d
  · have z : rank t (fun _ => False) = 0 := absent t (fun _ _ => id)
    have s := flat L C t ok (fun _ => False) (fun x m _ => by
      have a := alive x m
      have b : rank t (lone x) ≤ rank t (add x (fun _ => False)) :=
        mono t (fun _ _ e => .inl e)
      omega)
    simp only [not_false_eq_true,and_true] at s
    exact Nat.le_trans (Nat.mul_le_mul_left d (span L C f t ok))
      (ex t nd h (fun _ p => privateInside L C f s p))
  · have := Nat.mul_le_mul_left d cap
    have a : num L t ≤ (labels t).length := List.length_filter_le _ _
    omega

theorem barrier {d : Nat} (pos : 0 < d) (f : fundamental L C) (ex : expansion L C d)
    (t : Tree α) (nd : (labels t).Nodup) (alive : live t)
    (small : ∀ y, ¬ L y → num (C y) t ≤ d+1) (ok : checks L C t) :
    d * rank t full ≤ 2 * (labels t).length := by
  induction t with
  | leaf x => exact block L C f ex _ nd alive ok (by simp [rank,full]; omega)
  | join q l r a b =>
    by_cases h : d < q
    · obtain ⟨al,ar⟩ := childLive alive nd
      obtain ⟨cl,cr⟩ := children L C h small ok
      simp only [labels] at nd
      obtain ⟨dl,dr,_⟩ := List.nodup_append.mp nd
      simp only [num,labels,List.filter_append,List.length_append] at small
      have hl := a dl al (fun y hy => by have := small y hy; unfold num; omega) cl
      have hr := b dr ar (fun y hy => by have := small y hy; unfold num; omega) cr
      have u : rank (join q l r) full ≤ rank l full + rank r full := Nat.min_le_right _ _
      have m := Nat.mul_le_mul_left d u
      rw [Nat.mul_add] at m
      simp only [labels,List.length_append]
      omega
    · exact block L C f ex _ nd alive ok (by simp only [rank]; omega)

end
end LinearMatroid.BranchBarrier
