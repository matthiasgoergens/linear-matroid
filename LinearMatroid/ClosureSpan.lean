import LinearMatroid.CellSpan

/-! The fair sampling bound for arbitrary implication systems. -/
namespace LinearMatroid.ClosureSpan
open Classical SampleCut CellSpan
noncomputable section
variable {α ι : Type}

/-- Reverse chronological order. Each added cell must escape the closure
of the base together with the cells already processed. -/
def Legal (cl : Mask α → Mask α) (B : Mask α) : List α → Prop
  | [] => True
  | x :: xs => ¬ cl (fun y => B y ∨ y ∈ xs) x ∧ Legal cl B xs

variable (cl : Mask α → Mask α) (mono : ∀ A B, Sub A B → Sub (cl A) (cl B))
include mono in
theorem join {B : Mask α} {a b : List α}
    (ha : Legal cl B a) (hb : Legal cl (fun _ => False) b)
    (sub : ∀ x ∈ b, B x) : Legal cl (fun _ => False) (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons x xs ih =>
    rw [Legal] at ha
    rw [List.cons_append,Legal]
    refine ⟨fun h => ha.1 (mono _ _ ?_ x h), ih ha.2⟩
    intro y hy
    rcases List.mem_append.mp (hy.resolve_left id) with m|m
    · exact .inr m
    · exact .inl (sub y m)

def cells (row : ι → Mask α) (S : Mask ι) : Mask α := fun x => ∃ i, S i ∧ row i x

def fee (w : ι → Mask ι → Nat) (i : ι) (S : Mask ι) :=
  if S i then w i (fun j => S j ∧ j ≠ i) else 0

variable (row : ι → Mask α) (w : ι → Mask ι → Nat)
include mono in
theorem pack (wit : ∀ i S, ∃ a : List α, Legal cl (cells row S) a ∧
    (∀ x ∈ a, row i x) ∧ a.length = w i S)
    (xs : List ι) (nd : xs.Nodup) (S : Mask ι) :
    ∃ a : List α, Legal cl (fun _ => False) a ∧
      (∀ x ∈ a, ∃ i ∈ xs, S i ∧ row i x) ∧ a.length = bill (fee w) xs S := by
  induction xs with
  | nil => exact ⟨[],trivial,by simp,rfl⟩
  | cons i xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨b,hb,mb,len⟩ := ih tail
    change ∃ a : List α, _ ∧ _ ∧ a.length = fee w i S + bill (fee w) xs S
    have lift (x) (h : x ∈ b) : ∃ j ∈ i::xs, S j ∧ row j x := by
      obtain ⟨j,m,u⟩ := mb x h
      exact ⟨j,by simp [m],u⟩
    by_cases m : S i
    · obtain ⟨a,ha,ma,la⟩ := wit i (fun j => S j ∧ j ≠ i)
      have sub : ∀ x ∈ b, cells row (fun j => S j ∧ j ≠ i) x := by
        intro x h
        obtain ⟨j,mj,sj,v⟩ := mb x h
        exact ⟨j,⟨sj,fun e => fresh (e ▸ mj)⟩,v⟩
      refine ⟨a ++ b,join cl mono ha hb sub,?_,by simp [la,len,fee,m]⟩
      intro x h
      rcases List.mem_append.mp h with p|p
      · exact ⟨i,by simp,m,ma x p⟩
      · exact lift x p
    · exact ⟨b,hb,lift,by simp [fee,m,len]⟩

def price (w : ι → Mask ι → Nat) (i : ι) (S : Mask ι) :=
  if S i then 0 else w i S

theorem coins (xs ys : List ι) (sub : ∀ x ∈ ys, x ∈ xs) :
    mass xs (bill (price w) ys) = mass xs (bill (fee w) ys) := by
  induction ys with
  | nil => rfl
  | cons i ys ih =>
    have e (f : ι → Mask ι → Nat) :
        bill f (i::ys) = fun S => f i S + bill f ys S := by rfl
    have eq : mass xs (price w i) = mass xs (fee w i) := by
      rw [← symmetry xs i (sub i (by simp)) (fee w i)]
      congr 1
      funext S
      by_cases h : S i
      · simp [price,fee,SampleCut.flip,h]
      · have d : (fun j => SampleCut.flip i S j ∧ j ≠ i) = S := by
          funext j; by_cases u : j = i <;> simp [SampleCut.flip,u,h]
        have a : SampleCut.flip i S i := by simp [SampleCut.flip,h]
        simp only [price,fee,ite_eq_left a,ite_eq_right h,d]
    rw [e,e,linear,linear,eq,ih (by simp_all)]

include mono in
theorem budget (wit : ∀ i S, ∃ a : List α, Legal cl (cells row S) a ∧
    (∀ x ∈ a, row i x) ∧ a.length = w i S)
    (R : Nat) (bound : ∀ a, Legal cl (fun _ => False) a →
      (∀ x ∈ a, ∃ i, row i x) → a.length ≤ R)
    (xs : List ι) (nd : xs.Nodup) :
    mass xs (bill (price w) xs) ≤ mass xs (fun _ => R) := by
  rw [coins w xs xs (by simp)]
  have le (S : Mask ι) : bill (fee w) xs S ≤ R := by
    obtain ⟨a,h,m,e⟩ := pack cl mono row w wit xs nd S
    rw [← e]
    apply bound a h
    intro x u
    obtain ⟨i,_,_,v⟩ := m x u
    exact ⟨i,v⟩
  suffices ∀ (l : List ι) (f g : Mask ι → Nat), (∀ S, f S ≤ g S) → mass l f ≤ mass l g by
    exact this xs _ _ le
  intro l
  induction l with
  | nil => exact fun _ _ h => h _
  | cons i l ih =>
    intro f g h
    exact Nat.add_le_add (ih f g h) (ih _ _ (fun S => h (SampleCut.flip i S)))

end
end LinearMatroid.ClosureSpan
