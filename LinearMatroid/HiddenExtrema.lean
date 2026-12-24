import Std

/-! Count adaptive leaves by triangular evaluation. A leaf supplies
a slot product (Boolean-valued on shifts) and a witnessing shift. -/
namespace LinearMatroid.HiddenExtrema
variable {α : Type}

abbrev Leaf (α : Type) := (α → Bool) × α

def triangular : List (Leaf α) → Prop
  | [] => True
  | (p,x)::xs => p x = true ∧ (∀ y ∈ xs, p y.2 = false) ∧ triangular xs

def words : Nat → List (List (Fin 3))
  | 0 => [[]]
  | n+1 => (words n).map (0 :: ·) ++ (words n).map (1 :: ·) ++
    (words n).map (2 :: ·)

theorem count (n : Nat) : (words n).length = 3^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [words,List.length_append,List.length_map,ih,Nat.pow_succ]; omega

theorem exactLength {n : Nat} {a : List (Fin 3)} (h : a ∈ words n) :
    a.length = n := by
  induction n generalizing a with
  | zero => simp [words] at h; simp [h]
  | succ n ih =>
    simp only [words,List.mem_append,List.mem_map] at h
    rcases h with ((⟨b,hb,rfl⟩|⟨b,hb,rfl⟩)|⟨b,hb,rfl⟩) <;> simp [ih hb]

theorem distinct (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have h (x : Fin 3) : ((words n).map (x :: ·)).Nodup := by
      unfold List.Nodup at *
      rw [List.pairwise_map]
      simpa
    simp only [words,List.nodup_append,h,List.mem_append,List.mem_map]
    grind

def eval : List (Leaf α) → List (Fin 3) → α → Nat
  | (p,_)::xs, a::as, y => ((if p y then a.val else 0) + eval xs as y) % 3
  | _, _, _ => 0

@[simp] theorem reduced (xs : List (Leaf α)) (a : List (Fin 3)) (x : α) :
    eval xs a x % 3 = eval xs a x := by
  cases xs <;> cases a <;> simp [eval]

theorem recover (xs : List (Leaf α)) (t : triangular xs) (a b : List (Fin 3))
    (la : a.length = xs.length) (lb : b.length = xs.length)
    (eq : ∀ y ∈ xs, eval xs a y.2 = eval xs b y.2) : a = b := by
  induction xs generalizing a b with
  | nil => simp_all
  | cons z xs ih =>
    obtain ⟨p,x⟩ := z
    cases a with
    | nil => simp at la
    | cons a as =>
      cases b with
      | nil => simp at lb
      | cons b bs =>
        obtain ⟨diag,off,t⟩ := t
        simp only [List.length_cons,Nat.succ.injEq] at la lb
        have e := ih t as bs la lb (by
          intro y hy
          have h := eq y (by simp [hy])
          simpa [eval,off y hy] using h)
        subst bs
        have h := eq (p,x) (by simp)
        simp only [eval,diag,ite_true] at h
        have : a = b := by omega
        rw [this]

/-- Any d-coordinate ternary encoding of the sums, such as the
coefficient vectors of the polynomials, bounds the number of leaves. -/
theorem leaves (xs : List (Leaf α)) (t : triangular xs) (d : Nat)
    (code : List (Fin 3) → List (Fin 3))
    (range : ∀ a ∈ words xs.length, code a ∈ words d)
    (same : ∀ a b, code a = code b → ∀ y ∈ xs, eval xs a y.2 = eval xs b y.2) :
    xs.length ≤ d := by
  have nd : ((words xs.length).map code).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    have go (l : List (List (Fin 3))) (h : l.Nodup) (sub : l ⊆ words xs.length) :
        List.Pairwise (fun a b => code a ≠ code b) l := by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.nodup_cons] at h
        rw [List.pairwise_cons]
        refine ⟨?_,ih h.2 (fun x hx => sub (by simp [hx]))⟩
        intro b hb e
        have ab := recover xs t a b (exactLength (sub (by simp)))
          (exactLength (sub (by simp [hb]))) (same a b e)
        exact h.1 (ab.symm ▸ hb)
    exact go _ (distinct _) (fun _ h => h)
  have h := nd.length_le_of_subset (l₂ := words d) (by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact range a ha)
  rw [List.length_map,count,count] at h
  exact Nat.le_of_not_gt fun z => Nat.not_lt_of_ge h (Nat.pow_lt_pow_right (by decide) z)

end LinearMatroid.HiddenExtrema
