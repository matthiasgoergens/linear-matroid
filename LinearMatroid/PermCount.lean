/-
Counting permutations without a library.

`perms l` lists the permutations of `l`.  It has `fact l.length`
elements, they are distinct when `l` has no duplicates, and each is a
permutation of `l`.  `pow_le_fact`: `d ^ d ≤ 3 ^ d * fact d`, the
form of Stirling's bound that the cut barrier needs.
-/
namespace LinearMatroid.PermCount

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-! ### `d ^ d ≤ 3 ^ d * d!` -/

theorem poly (j k : Nat) (h : j ≤ k) :
    (k + 1) * (k * k + j * k + j * j) ≤ k * (k * k + (j + 1) * k + (j + 1) * (j + 1)) := by
  have h1 : j * j ≤ j * k := Nat.mul_le_mul_left j h
  simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm, Nat.mul_left_comm] at *
  omega

theorem euler_step (k : Nat) : ∀ j, j ≤ k →
    (k + 1) ^ j * (k * k) ≤ k ^ j * (k * k + j * k + j * j) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro h
    have a := ih (by omega)
    have b := poly j k (by omega)
    calc (k + 1) ^ (j + 1) * (k * k)
        = (k + 1) * ((k + 1) ^ j * (k * k)) := by
          rw [Nat.pow_succ, Nat.mul_comm ((k + 1) ^ j) (k + 1), Nat.mul_assoc]
      _ ≤ (k + 1) * (k ^ j * (k * k + j * k + j * j)) := Nat.mul_le_mul_left _ a
      _ = k ^ j * ((k + 1) * (k * k + j * k + j * j)) := Nat.mul_left_comm _ _ _
      _ ≤ k ^ j * (k * (k * k + (j + 1) * k + (j + 1) * (j + 1))) := Nat.mul_le_mul_left _ b
      _ = k ^ (j + 1) * (k * k + (j + 1) * k + (j + 1) * (j + 1)) := by
          rw [Nat.pow_succ, Nat.mul_assoc]

/-- `(1 + 1/k)^k ≤ 3`. -/
theorem euler (k : Nat) : (k + 1) ^ k ≤ 3 * k ^ k := by
  by_cases z : k = 0
  · subst z
    simp
  · have a := euler_step k k (Nat.le_refl _)
    have e : k ^ k * (k * k + k * k + k * k) = 3 * k ^ k * (k * k) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm]
      congr 1
      omega
    rw [e] at a
    exact Nat.le_of_mul_le_mul_right a (Nat.mul_pos (by omega) (by omega))

theorem pow_le_fact (d : Nat) : d ^ d ≤ 3 ^ d * fact d := by
  induction d with
  | zero => simp [fact]
  | succ d ih =>
    calc (d + 1) ^ (d + 1) = (d + 1) ^ d * (d + 1) := by rw [Nat.pow_succ]
      _ ≤ 3 * d ^ d * (d + 1) := Nat.mul_le_mul_right _ (euler d)
      _ ≤ 3 * (3 ^ d * fact d) * (d + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ih)
      _ = 3 ^ (d + 1) * fact (d + 1) := by
          simp only [fact, Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

/-! ### Permutations -/

variable {α : Type} [DecidableEq α]

/-- All ways to insert `a` into `l`. -/
def insertions (a : α) : List α → List (List α)
  | [] => [[a]]
  | b :: l => (a :: b :: l) :: (insertions a l).map (b :: ·)

def perms : List α → List (List α)
  | [] => [[]]
  | a :: l => (perms l).flatMap (insertions a)

omit [DecidableEq α] in
theorem insertions_length (a : α) (l : List α) : (insertions a l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [insertions, ih]

omit [DecidableEq α] in
theorem insertions_perm (a : α) (l x : List α) (h : x ∈ insertions a l) : x.Perm (a :: l) := by
  induction l generalizing x with
  | nil =>
    simp only [insertions, List.mem_singleton] at h
    subst h
    exact List.Perm.refl _
  | cons b l ih =>
    simp only [insertions, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨y, hy, rfl⟩
    · exact List.Perm.refl _
    · exact ((ih y hy).cons b).trans (List.Perm.swap a b l)

theorem insertions_erase (a : α) (l x : List α) (na : a ∉ l) (h : x ∈ insertions a l) :
    x.erase a = l := by
  induction l generalizing x with
  | nil =>
    simp only [insertions, List.mem_singleton] at h
    subst h
    simp
  | cons b l ih =>
    simp only [insertions, List.mem_cons, List.mem_map] at h
    have nb : b ≠ a := fun e => na (by simp [e])
    have nl : a ∉ l := fun m => na (by simp [m])
    rcases h with rfl | ⟨y, hy, rfl⟩
    · simp
    · rw [List.erase_cons_tail (by simpa using nb), ih y nl hy]

omit [DecidableEq α] in
theorem insertions_nodup (a : α) (l : List α) (na : a ∉ l) : (insertions a l).Nodup := by
  induction l with
  | nil => simp [insertions]
  | cons b l ih =>
    have nb : a ≠ b := fun e => na (by simp [e])
    have nl : a ∉ l := fun m => na (by simp [m])
    simp only [insertions, List.nodup_cons, List.mem_map, not_exists, not_and]
    refine ⟨fun y _ e => ?_, ?_⟩
    · injection e with e1 _
      exact nb e1.symm
    · exact List.pairwise_map.mpr
        (List.Pairwise.imp (fun h e => h (List.cons.inj e).2) (ih nl))

omit [DecidableEq α] in
theorem perms_perm (l x : List α) (h : x ∈ perms l) : x.Perm l := by
  induction l generalizing x with
  | nil =>
    simp only [perms, List.mem_singleton] at h
    subst h
    exact List.Perm.refl _
  | cons a l ih =>
    simp only [perms, List.mem_flatMap] at h
    obtain ⟨p, hp, hx⟩ := h
    exact (insertions_perm a p x hx).trans ((ih p hp).cons a)

omit [DecidableEq α] in
theorem perms_length (l : List α) : (perms l).length = fact l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have each : ∀ p ∈ perms l, (insertions a p).length = l.length + 1 := by
      intro p hp
      rw [insertions_length, (perms_perm l p hp).length_eq]
    have len : ∀ (L : List (List α)), (∀ p ∈ L, (insertions a p).length = l.length + 1) →
        (L.flatMap (insertions a)).length = L.length * (l.length + 1) := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons q L ihL =>
        intro hq
        have a1 := hq q (by simp)
        have a2 := ihL (fun p hp => hq p (by simp [hp]))
        simp only [List.flatMap_cons, List.length_append, List.length_cons, a1, a2,
          Nat.succ_mul]
        omega
    simp only [perms, len _ each, ih, List.length_cons, fact]
    exact Nat.mul_comm _ _

omit [DecidableEq α] in
theorem flatMap_nodup {β : Type} (f : α → List β) (L : List α)
    (each : ∀ p ∈ L, (f p).Nodup)
    (disj : L.Pairwise (fun p q => ∀ x, x ∈ f p → x ∉ f q)) : (L.flatMap f).Nodup := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨d1, d2⟩ := List.pairwise_cons.mp disj
    rw [List.flatMap_cons]
    refine List.pairwise_append.mpr ⟨each p (by simp), ih (fun q hq => each q (by simp [hq])) d2, ?_⟩
    intro x hx y hy e
    subst e
    obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.mp hy
    exact d1 q hq x hx hxq

theorem perms_nodup (l : List α) (nd : l.Nodup) : (perms l).Nodup := by
  induction l with
  | nil => simp [perms]
  | cons a l ih =>
    obtain ⟨na, nl⟩ := List.nodup_cons.mp nd
    have fresh : ∀ p ∈ perms l, a ∉ p := fun p hp m => na ((perms_perm l p hp).mem_iff.mp m)
    simp only [perms]
    refine flatMap_nodup _ _ (fun p hp => insertions_nodup a p (fresh p hp)) ?_
    refine List.Pairwise.imp_of_mem ?_ (ih nl)
    intro p q hp hq ne x hx hx'
    exact ne ((insertions_erase a p x (fresh p hp) hx).symm.trans
      (insertions_erase a q x (fresh q hq) hx'))

end LinearMatroid.PermCount
