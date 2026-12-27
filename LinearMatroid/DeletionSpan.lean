import LinearMatroid.ClosureSpan

/-! One closure can protect all allowed row deletions. A family of
thinnings is only used for the length proof, not by the algorithm. -/
namespace LinearMatroid.DeletionSpan
open Classical ClosureSpan
noncomputable section
variable {α : Type}

def cut (a b : Mask α) : Mask α := fun x => a x ∧ b x

/-- A cell must be redundant in every allowed restriction containing it. -/
def robust (cl : Mask α → Mask α) (family : Mask α → Prop)
    (a : Mask α) (x : α) :=
  ∀ u, family u → u x → cl (cut a u) x

variable (cl : Mask α → Mask α) (family : Mask α → Prop)
variable (mono : ∀ a b, Sub a b → Sub (cl a) (cl b))

include mono in
theorem closed (ext : ∀ a, Sub a (cl a))
    (idem : ∀ a, Sub (cl (cl a)) (cl a)) (a : Mask α) :
    Sub a (robust cl family a) ∧
    Sub (robust cl family (robust cl family a)) (robust cl family a) := by
  constructor
  · exact fun x h u _ m => ext _ x ⟨h,m⟩
  · intro x h u hu m
    apply idem _ x
    exact mono _ _ (fun y e => e.1 u hu e.2) x (h u hu m)

include mono in
theorem increasing (a b : Mask α) (sub : Sub a b) :
    Sub (robust cl family a) (robust cl family b) := by
  intro x h u hu m
  exact mono _ _ (fun y e => ⟨sub y e.1,e.2⟩) x (h u hu m)

def seen (l : List α) : Mask α := fun x => False ∨ x ∈ l

/-- A probe gets credit only when its own restricted prefix sees a jump. -/
def jumps (probe : Mask α) : List α → List α
  | [] => []
  | x :: xs =>
    if probe x ∧ ¬cl (cut (seen xs) probe) x then x :: jumps probe xs
    else jumps probe xs

include mono in
theorem valid (p : Mask α) (l : List α) :
    Legal cl (fun _ => False) (jumps cl p l) ∧
    ∀ x ∈ jumps cl p l, x ∈ l ∧ p x := by
  induction l with
  | nil => exact ⟨trivial,by simp [jumps]⟩
  | cons x l ih =>
    rw [jumps]
    split
    next h =>
      rw [Legal]
      refine ⟨⟨fun bad => h.2 (mono _ _ ?_ x bad),ih.1⟩,?_⟩
      · intro y e
        have v := ih.2 y (e.resolve_left id)
        exact ⟨Or.inr v.1,v.2⟩
      · intro y e
        rcases List.mem_cons.mp e with rfl | m
        · exact ⟨by simp,h.1⟩
        · exact ⟨List.mem_cons_of_mem _ (ih.2 y m).1,(ih.2 y m).2⟩
    next =>
      exact ⟨ih.1,fun y m => ⟨List.mem_cons_of_mem _ (ih.2 y m).1,(ih.2 y m).2⟩⟩

def bill (ps : List (Mask α)) (l : List α) :=
  (ps.map fun p => (jumps cl p l).length).sum

include mono in
theorem step (ps : List (Mask α)) (l : List α) (x : α) (u : Mask α)
    (esc : ¬cl (cut (seen l) u) x) :
    bill cl ps l + (ps.filter fun p => decide (p x ∧ Sub p u)).length ≤
      bill cl ps (x::l) := by
  induction ps with
  | nil => simp [bill]
  | cons p ps ih =>
    have ok : p x ∧ Sub p u → p x ∧ ¬cl (cut (seen l) p) x :=
      fun h => ⟨h.1, fun e => esc (mono _ _ (fun y m => ⟨m.1,h.2 y m.2⟩) x e)⟩
    simp only [bill,List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true_eq] at *
    rw [jumps]
    split <;> split <;> (try simp only [List.length_cons]) <;> first | omega | grind

include mono in
theorem height (ps : List (Mask α)) (q H : Nat) (active : Mask α)
    (cover : ∀ u, family u → ∀ x, active x → u x →
      q ≤ (ps.filter fun p => decide (p x ∧ Sub p u)).length)
    (bound : ∀ l : List α, Legal cl (fun _ => False) l →
      (∀ x ∈ l, active x) → l.length ≤ H)
    (l : List α) (legal : Legal (robust cl family) (fun _ => False) l)
    (yes : ∀ x ∈ l, active x) :
    l.length * q ≤ ps.length * H := by
  have low : l.length * q ≤ bill cl ps l := by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [Legal] at legal
      obtain ⟨u,e⟩ := not_forall.mp legal.1
      obtain ⟨hu,e⟩ := Classical.not_imp.mp e
      obtain ⟨m,esc⟩ := Classical.not_imp.mp e
      have a := step cl mono ps l x u esc
      have b := cover u hu x (yes x (by simp)) m
      have c := ih legal.2 (fun y v => yes y (List.mem_cons_of_mem _ v))
      rw [List.length_cons,Nat.succ_mul]
      omega
  apply Nat.le_trans low
  clear low cover
  induction ps with
  | nil => simp [bill]
  | cons p ps ih =>
    have h := valid cl mono p l
    have := bound _ h.1 (fun y e => yes y (h.2 y e).1)
    rw [List.length_cons,Nat.succ_mul]
    change (jumps cl p l).length + bill cl ps l ≤ _
    omega

end
end LinearMatroid.DeletionSpan
