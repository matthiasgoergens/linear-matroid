import LinearMatroid.ContactForest

/-! Forest certificates for hidden blocks of an exchange graph. -/
namespace LinearMatroid.Seal
open ContactForest
variable {α : Type}

theorem nonneg (block : α → Nat) (E : List (α × α))
    (ordered : ∀ e ∈ E, block e.1 ≤ block e.2) :
    0 ≤ weight (fun x => ↑(block x)) E := by
  unfold weight
  induction E with
  | nil => simp
  | cons e es ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp ordered
    specialize ih b
    simp only [List.map_cons,List.sum_cons] at *
    omega

theorem zero_iff (block : α → Nat) (E : List (α × α))
    (ordered : ∀ e ∈ E, block e.1 ≤ block e.2) :
    weight (fun x => ↑(block x)) E = 0 ↔ ∀ e ∈ E, block e.1 = block e.2 := by
  induction E with
  | nil => simp [weight]
  | cons e es ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp ordered
    have lo := nonneg block es b
    rw [List.forall_mem_cons,← ih b]
    unfold weight at *
    simp only [List.map_cons,List.sum_cons] at *
    omega

/-- No decoder edge can cross a block boundary. This statement needs
neither a tie-breaking rule nor acyclicity of the decoded edges. -/
theorem noCross (block : α → Nat) (E F : List (α × α))
    (internal : ∀ e ∈ E, block e.1 = block e.2)
    (ordered : ∀ e ∈ F, block e.1 ≤ block e.2)
    (left : (F.map Prod.fst).Perm (E.map Prod.fst))
    (right : (F.map Prod.snd).Perm (E.map Prod.snd)) :
    ∀ e ∈ F, block e.1 = block e.2 := by
  let p := fun x => (block x : Int)
  have z : weight p E = 0 :=
    (zero_iff block E (fun e h => Nat.le_of_eq (internal e h))).mpr internal
  apply (zero_iff block F ordered).mp
  change weight p F = 0
  rw [signed] at z ⊢
  have S {l r : List Int} (h : l.Perm r) : l.sum = r.sum := by
    induction h with
    | nil => rfl
    | cons | swap | trans => (try simp only [List.sum_cons] at *) <;> omega
  rw [S (right.map p),S (left.map p),z]

/-- An outsider either stayed with a winner or arrived strictly
after its removal. All block numbers increase across a crossing. -/
theorem crossing (stamp : α → Nat) (whenClosed : α → Nat)
    (block : α → Nat) (edge : α → α → Prop)
    (early : ∀ x y, edge x y → stamp y ≤ whenClosed x → block x = block y)
    (inside : ∀ x y, edge x y → stamp y ≤ whenClosed y)
    (numbered : ∀ x y, whenClosed x < whenClosed y → block x < block y)
    (x y : α) (e : edge x y) :
    block x = block y ∨ (block x < block y ∧ whenClosed x < stamp y) := by
  by_cases h : stamp y ≤ whenClosed x
  · exact Or.inl (early x y e h)
  · exact Or.inr ⟨numbered x y (Nat.lt_of_lt_of_le (by omega) (inside x y e)), by omega⟩

/-- The maximum price from the crossing support at a loser
is below its position. -/
theorem prices (actual : α → Nat) (closing : α → Nat)
    (x y : α) (rows : List α) (mem : x ∈ rows)
    (cheap : actual x ≤ closing x) (late : ∀ z ∈ rows, closing z < actual y) :
    actual x ≤ closing x ∧ closing x ≤ (rows.map closing).foldr max 0 ∧
    (rows.map closing).foldr max 0 < actual y := by
  have pos := late x mem
  refine ⟨cheap,?_⟩
  clear cheap
  induction rows with
  | nil => simp at mem
  | cons a l ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp late
    simp only [List.map_cons,List.foldr_cons]
    have cap : (l.map closing).foldr max 0 < actual y := by
      clear ih mem late
      induction l with
      | nil => simp; omega
      | cons b l ih =>
        obtain ⟨p,q⟩ := List.forall_mem_cons.mp t
        have := ih q; simp only [List.map_cons,List.foldr_cons]; omega
    rcases List.mem_cons.mp mem with rfl | m
    · omega
    · have := ih m t; omega

/-- Per-label charge for discarded triggers. List smallest denominator
first, and scale all fractions by any common positive multiple. -/
theorem triggers (D : Nat) (xs : List Nat) (a : Nat)
    (valid : ∀ i, i < xs.length → a * xs[i]! * 2^i ≤ D) :
    a * xs.sum ≤ 2 * D := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    have start := valid 0 (by simp)
    simp at start
    have step := ih (a*2) (by
      intro i hi
      have s := valid (i+1) (by simpa using hi)
      simpa [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using s)
    rw [List.sum_cons,Nat.mul_add]
    rw [Nat.mul_right_comm] at step
    omega

/-- A common integer scaling permits prior averages and per-label
accounts. Two exchanges per exceptional vertex are allowed. -/
theorem errorBudget (n H z dropped misses : Nat)
    (pos : 0 < H)
    (cover : (32768 * H) * z ≤ 102 * (n * H))
    (charge : 1024 * dropped ≤ 2 * n)
    (total : misses ≤ 2*z + dropped) : 96 * misses ≤ n := by
  have h : 32768 * z ≤ 102*n := by
    rw [Nat.mul_right_comm,← Nat.mul_assoc] at cover
    exact Nat.le_of_mul_le_mul_right cover pos
  omega

end LinearMatroid.Seal
