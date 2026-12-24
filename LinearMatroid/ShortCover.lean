import Std

/-! Compress cross-intersecting witness families into one batch of tests. -/
namespace LinearMatroid.ShortCover
open Classical
noncomputable section
variable {α : Type}

def colors : List α → List (α → Bool)
  | [] => [fun _ => false]
  | x::xs => (colors xs).map (fun c y => if y = x then true else c y) ++
             (colors xs).map (fun c y => if y = x then false else c y)

theorem size (xs : List α) : (colors xs).length = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [colors,ih,Nat.pow_succ]; omega

def agree (P : α → Prop) (v c : α → Bool) (xs : List α) :=
  ∀ y ∈ xs, P y → c y = v y

def ways (P : α → Prop) (v : α → Bool) (xs : List α) :=
  ((colors xs).filter fun c => decide (agree P v c xs)).length

theorem mass (P : α → Prop) (v : α → Bool) (xs : List α) (nd : xs.Nodup) :
    ways P v xs * 2^(xs.filter (fun y => decide (P y))).length = 2^xs.length := by
  induction xs with
  | nil => simp [ways,colors,agree]
  | cons x xs ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    have step (b : Bool) (c : α → Bool) :
        agree P v (fun y => if y = x then b else c y) (x::xs) ↔
        (P x → b = v x) ∧ agree P v c xs := by
      unfold agree
      simp only [List.forall_mem_cons, ite_true]
      have ne : ∀ y ∈ xs, y ≠ x := by grind
      grind
    have h := ih tail
    unfold ways at *
    rw [colors,List.filter_append,List.length_append,List.filter_map,List.filter_map,
      List.length_map,List.length_map]
    simp only [Function.comp_def,step]
    have empty (l : List (α → Bool)) : l.filter (fun _ => false) = [] := by
      induction l <;> simp_all only [List.filter_nil,List.filter_cons_of_neg,Bool.false_eq_true,not_false_eq_true]
    by_cases e : P x
    · cases t : v x <;>
        simp [empty,e,Nat.pow_succ,← Nat.mul_assoc,h]
    · simp [e,Nat.pow_succ,Nat.add_mul,h]; omega

def hits {β : Type} (xs : List α) (ys : List β) (f : α → β → Bool) :=
  (xs.map fun x => (ys.filter (f x)).length).sum

theorem flip {β : Type} (xs : List α) (ys : List β) (f : α → β → Bool) :
    hits xs ys f = hits ys xs (fun y x => f x y) := by
  induction xs with
  | nil => induction ys <;> simp [hits] at * <;> assumption
  | cons x xs ih =>
    suffices hits ys (x::xs) (fun y x => f x y) =
        (ys.filter (f x)).length + hits ys xs (fun y x => f x y) by
      rw [this,← ih]; simp [hits]
    clear ih
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      unfold hits at *
      cases h : f x y <;> simp [h] at * <;> omega

theorem sandwich {β : Type} (xs : List α) (ys : List β) (f : α → β → Bool)
    (a b : Nat) (h : ∀ x ∈ xs, (ys.filter (f x)).length * a ≤ b) :
    hits xs ys f * a ≤ xs.length * b := by
  induction xs with
  | nil => simp [hits]
  | cons x xs ih =>
    have t := ih (fun y m => h y (.tail _ m))
    have s := h x (.head _)
    unfold hits at *
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Each retained test i has a private pair of opposing claims. -/
theorem compress (xs : List α) (nd : xs.Nodup) (A B : α → List α)
    (d : Nat) (small : ∀ i ∈ xs, (A i).length + (B i).length ≤ d)
    (cross : ∀ i ∈ xs, ∀ j ∈ xs, ∃ z ∈ xs, z ∈ A i ∧ z ∈ B j)
    (priv : ∀ i ∈ xs, ∀ z ∈ xs, z ∈ A i → z ∈ B i → z = i) :
    xs.length ≤ d * 2^d := by
  let p (i y : α) := y ∈ A i ∨ y ∈ B i
  let v (i y : α) := decide (y ∈ A i)
  let f (i : α) (c : α → Bool) := decide (agree (p i) (v i) c xs)
  have upper (c : α → Bool) : (xs.filter (fun i => f i c)).length ≤ d := by
    let l := xs.filter (fun i => f i c)
    by_cases em : l = []
    · change l.length ≤ d
      simp [em]
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil l em
    have ok (j : α) (m : j ∈ l) : j ∈ xs ∧ agree (p j) (v j) c xs := by
      simpa [l,f] using m
    obtain ⟨mi,ci⟩ := ok i hi
    have sub : l ⊆ A i := by
      intro j mj
      obtain ⟨mj,cj⟩ := ok j mj
      obtain ⟨z,mz,a,b⟩ := cross i mi j mj
      have eq := (ci z mz (.inl a)).symm.trans (cj z mz (.inr b))
      have az : z ∈ A j := by simpa [v,a] using eq
      exact priv j mj z mz az b ▸ a
    have nl : l.Nodup := nd.sublist List.filter_sublist
    exact Nat.le_trans (nl.length_le_of_subset sub) (Nat.le_trans (Nat.le_add_right _ _) (small i mi))
  have u := sandwich (colors xs) xs (fun c i => f i c) 1 d
    (fun c _ => by simpa using upper c)
  rw [Nat.mul_one,← flip xs (colors xs) f,size] at u
  have lower (l : List α) (s : l ⊆ xs) :
      l.length * 2^xs.length ≤ hits l (colors xs) f * 2^d := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have m := small i (s (.head _))
      have sub : (xs.filter fun y => @decide (p i y) (propDecidable _)) ⊆ (A i ++ B i) := by
        intro y h
        exact List.mem_append.mpr (@of_decide_eq_true (p i y) (propDecidable _) (List.mem_filter.mp h).2)
      have nd' := nd.sublist (List.filter_sublist (p := fun y => @decide (p i y) (propDecidable _)))
      have len := nd'.length_le_of_subset sub
      rw [List.length_append] at len
      have w : 2^xs.length ≤ ((colors xs).filter (f i)).length * 2^d :=
        Nat.le_trans (Nat.le_of_eq (mass (p i) (v i) xs nd).symm)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_trans len m)))
      have t := ih (fun _ h => s (.tail _ h))
      unfold hits at *
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
      omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^xs.length from Nat.pow_pos (by decide))
  exact Nat.le_trans (lower xs (fun _ h => h)) (Nat.le_trans (Nat.mul_le_mul_right _ u)
    (by rw [Nat.mul_comm (2^xs.length),Nat.mul_right_comm]; exact Nat.le_refl _))

def separates (L W : List α → Prop) (xs : List α) :=
  ∀ a, L a → ∀ b, W b → ∃ z ∈ xs, z ∈ a ∧ z ∈ b

theorem batch (L W : List α → Prop) (d : Nat)
    (small : ∀ a, L a → ∀ b, W b → a.length + b.length ≤ d)
    (xs : List α) (nd : xs.Nodup) (sep : separates L W xs) :
    ∃ h : List α, h ⊆ xs ∧ h.length ≤ d * 2^d ∧ separates L W h := by
  by_cases e : ∃ i ∈ xs, separates L W (xs.erase i)
  · obtain ⟨i,m,t⟩ := e
    have dec : (xs.erase i).length < xs.length :=
      by rw [List.length_erase_of_mem m]; have := List.length_pos_of_mem m; omega
    obtain ⟨h,s,l,c⟩ := batch L W d small (xs.erase i) (nd.erase _) t
    exact ⟨h,fun _ a => List.mem_of_mem_erase (s a),l,c⟩
  have pair (i : α) : ∃ ab : List α × List α, i ∈ xs →
      L ab.1 ∧ W ab.2 ∧ ∀ z ∈ xs, z ∈ ab.1 → z ∈ ab.2 → z = i := by
    by_cases h : i ∈ xs
    · have bad : ¬ separates L W (xs.erase i) := fun t => e ⟨i,h,t⟩
      unfold separates at bad
      obtain ⟨a,ha⟩ := Classical.not_forall.mp bad
      obtain ⟨la,f⟩ := Classical.not_imp.mp ha
      obtain ⟨b,hb⟩ := Classical.not_forall.mp f
      obtain ⟨wb,g⟩ := Classical.not_imp.mp hb
      exact ⟨(a,b),fun _ => ⟨la,wb,fun z m u v => Classical.byContradiction
        (fun ne => g ⟨z,(List.mem_erase_of_ne ne).mpr m,u,v⟩)⟩⟩
    exact ⟨([],[]),fun m => absurd m h⟩
  let t := fun i => Classical.choose (pair i)
  have ht := fun i => Classical.choose_spec (pair i)
  exact ⟨xs,fun _ m => m,compress xs nd (fun i => (t i).1) (fun i => (t i).2) d
    (fun i m => small _ (ht i m).1 _ (ht i m).2.1)
    (fun i m j n => sep _ (ht i m).1 _ (ht j n).2.1)
    (fun i m => (ht i m).2.2),sep⟩
termination_by xs.length

def loss (L : List α → Prop) (h : List α) (ans : α → Bool) :=
  ∃ a, L a ∧ ∀ i ∈ h, i ∈ a → ans i = true

theorem predict {L W : List α → Prop} {h : List α} (sep : separates L W h)
    (ans : α → Bool) :
    ((∃ a, L a ∧ ∀ i ∈ a, ans i = true) → loss L h ans) ∧
    ((∃ b, W b ∧ ∀ i ∈ b, ans i = false) → ¬ loss L h ans) := by
  constructor
  · rintro ⟨a,m,t⟩
    exact ⟨a,m,fun i _ u => t i u⟩
  · rintro ⟨b,m,t⟩ ⟨a,n,u⟩
    obtain ⟨z,r,s,v⟩ := sep a n b m
    exact Bool.noConfusion ((t z v).symm.trans (u z r s))

end
end LinearMatroid.ShortCover
