import LinearMatroid.HiddenFrame

/-! Row ranks along the unknown greedy flag, under simultaneous nominations. -/
namespace LinearMatroid.PrefixRows
open Freeze HiddenFrame
variable {α : Type}

def gain (M : Rank α) (P X : Mask α) := M.r (join P X) - M.r P

/-- Future nominees, in reverse price order. Each has a hyperplane
containing the prefix, retained rows and cheaper future nominees. -/
inductive Extend (M : Rank α) (R : Mask α) : Mask α → Mask α → Prop
  | nil (P) : Extend M R P P
  | step {P Q} (w : α) (h : Extend M R P Q)
      (fresh : M.r (join Q R) < M.r (add w (join Q R))) :
      Extend M R P (add w Q)

theorem preserve {M : Rank α} {R P Q X : Mask α}
    (h : Extend M R P Q) (s : Sub X R) : gain M Q X = gain M P X := by
  induction h with
  | nil => rfl
  | @step Q w _ f ih =>
    rw [← ih]
    have a := Rank.smaller (A := Q) (fun _ u => Or.inl u) f
    have b := Rank.smaller (A := join Q X) (fun y u => Or.imp id (s y) u) f
    have := M.step w Q
    have := M.step w (join Q X)
    unfold gain
    rw [show join (add w Q) X = add w (join Q X) by funext z; simp [join,add,or_assoc]]
    omega

def rows (t : List α) : Mask α := fun b => b ∈ t
def dropRow (X : Mask α) (b : α) : Mask α := fun y => X y ∧ y ≠ b

/-- A circuit via the test that every member is redundant, but no
member of any proper subset is redundant. -/
def circuit (M : Rank α) (P C : Mask α) :=
  (∃ b, C b) ∧
  (∀ b, C b → gain M P C = gain M P (dropRow C b)) ∧
  ∀ b c, C b → C c → b ≠ c →
    gain M P (dropRow (dropRow C b) c) < gain M P (dropRow C b)

def width (M : Rank α) (P R : Mask α) (d : Nat) :=
  ∀ t : List α, t.Nodup → Sub (rows t) R → circuit M P (rows t) → t.length ≤ d

theorem inheritWidth {M : Rank α} {P Q R B : Mask α} {d : Nat}
    (h : Extend M R P Q) (rb : Sub R B) (bound : width M P B d) :
    width M Q R d := by
  intro t nd tr ct
  apply bound t nd (fun y u => rb y (tr y u))
  have one (b) := preserve h (X := dropRow (rows t) b) (fun y u => tr y u.1)
  refine ⟨ct.1, fun b u => ?_, fun b c u v ne => ?_⟩
  · rw [← preserve h tr, ← one]; exact ct.2.1 b u
  · rw [← one, ← preserve h (X := dropRow (dropRow (rows t) b) c) (fun y a => tr y a.1.1)]
    exact ct.2.2 b c u v ne

/-- A minimal explanation becomes a circuit just after the item arrives. -/
theorem newCircuit (M : Rank α) (P T : Mask α) (x : α)
    (nonempty : ∃ b, T b) (dep : Sp M (join P T) x)
    (ess : ∀ b, T b → ¬ Sp M (join P (dropRow T b)) x)
    (mono : ∀ X Y : Mask α, Sub X Y → M.r X ≤ M.r Y) :
    circuit M (add x P) T := by
  have split (b) (u : T b) : add b (join P (dropRow T b)) = join P T := by
    funext z; unfold add join dropRow; grind
  have independent (b) (u : T b) : M.r (join P (dropRow T b)) < M.r (join P T) := by
    apply Nat.lt_of_not_ge
    intro e
    apply ess b u
    apply substSpan (b := b)
    · rw [split b u]; exact dep
    · unfold Sp; rw [split b u]; exact e
  have comm (Y : Mask α) : join (add x P) Y = add x (join P Y) := by
    funext z; simp [join,add,or_assoc]
  have rises (b) (u : T b) := Nat.lt_of_not_ge (ess b u)
  refine ⟨nonempty, fun b u => ?_, fun b c u v ne => ?_⟩
  · unfold gain; rw [comm, comm]
    have := independent b u
    have := rises b u
    have := M.step x (join P (dropRow T b))
    have := M.step x (join P T)
    have st := M.step b (join P (dropRow T b))
    rw [split b u] at st
    unfold Sp at dep
    apply congrArg (fun n => n - M.r (add x P)); omega
  · let Y := join P (dropRow (dropRow T b) c)
    have h := independent c v
    rw [← split c v] at h
    have k := Rank.smaller (A := Y) (by unfold Sub Y join dropRow; grind) h
    rw [show add c Y = join P (dropRow T b) by funext y; unfold add Y join dropRow; grind] at k
    have := rises b u
    have := M.step x Y
    have := mono (add x P) (add x Y) (by unfold Sub add Y join; grind)
    unfold gain; rw [comm, comm]
    change M.r (add x Y) - _ < _
    omega

/-- All rows nominating x must occur in every minimal explanation. -/
theorem collision (M : Rank α) (P B : Mask α) (x : α)
    (group t : List α) (d : Nat)
    (nd : group.Nodup) (live : group ≠ [])
    (nominated : ∀ b ∈ group, ¬ Sp M (join P (dropRow B b)) x)
    (nt : t.Nodup) (tb : Sub (rows t) B)
    (dep : Sp M (join P (rows t)) x)
    (ess : ∀ b, rows t b → ¬ Sp M (join P (dropRow (rows t) b)) x)
    (mono : ∀ X Y : Mask α, Sub X Y → M.r X ≤ M.r Y)
    (bound : width M (add x P) B d) : group.length ≤ d := by
  have sub : group ⊆ t := by
    intro b u
    apply Classical.byContradiction
    intro e
    apply nominated b u
    apply up dep
    intro y a
    exact Or.imp id (fun z => ⟨tb y z, fun eq => e (eq ▸ z)⟩) a
  have nonempty : ∃ b, rows t b := by
    obtain ⟨b,h⟩ := List.exists_mem_of_ne_nil group live
    exact ⟨b, sub h⟩
  exact Nat.le_trans (nd.length_le_of_subset sub)
    (bound t nt tb (newCircuit M P (rows t) x nonempty dep ess mono))

theorem halve (r : Nat → Nat) (d : Nat)
    (dec : ∀ i, r (i+1) ≤ r i)
    (pay : ∀ i, r i ≤ d * (r i - r (i+1))) :
    2 * r d ≤ r 0 := by
  have aux (i : Nat) : d * r i + i * r i ≤ d * r 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := pay i
      rw [Nat.mul_sub] at h
      have := Nat.mul_le_mul_left i (dec i)
      have := Nat.mul_le_mul_left d (dec i)
      have := dec i
      rw [Nat.succ_mul]
      omega
  by_cases z : d = 0
  · have := pay 0; simp [z] at *; omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero z)
  rw [Nat.two_mul, Nat.mul_add]
  exact aux d

end LinearMatroid.PrefixRows

namespace LinearMatroid.PrefixRows

/-- At width two, charge each oversized group once. The charge is
discounted by the number of subsequent rounds. -/
def debt (e : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => debt e i + 2^i * e i

theorem discount (r e : Nat → Nat)
    (pay : ∀ i, 2 * r (i+1) ≤ r i + e i) (k : Nat) :
    2^k * r k ≤ r 0 + debt e k := by
  induction k with
  | zero => simp [debt]
  | succ i ih =>
    have h := Nat.mul_le_mul_left (2^i) (pay i)
    rw [← Nat.mul_assoc, Nat.mul_add, ← Nat.pow_succ] at h
    rw [debt, ← Nat.add_assoc]; exact Nat.le_trans h (Nat.add_le_add_right ih _)

end LinearMatroid.PrefixRows

namespace LinearMatroid.PrefixRows
open HiddenFrame Freeze
variable {α : Type}

/-- A flat containing the retained earlier candidates contains the
whole earlier prefix, provided omitted items all lost. -/
theorem ghosts (M : Rank α) (F A : Mask α) (xs : List α)
    (flat : ∀ x, Sp M F x → F x)
    (kept : Sub (seen A xs) F)
    (skip : ∀ x t, (∃ u, xs = u ++ x :: t) → ¬ A x → Sp M (rows t) x) :
    Sub (rows xs) F := by
  induction xs with
  | nil => simp [Sub, rows]
  | cons x t ih =>
    have tail := ih (fun y u => kept y ⟨List.mem_cons_of_mem _ u.1,u.2⟩)
      (fun y l ⟨u,h⟩ => skip y l ⟨x::u, by simp [h]⟩)
    intro y h
    rcases List.mem_cons.mp h with rfl | v
    · by_cases a : A y
      · exact kept y ⟨by simp,a⟩
      · exact flat y (up (skip y t ⟨[],rfl⟩ a) tail)
    · exact tail y v

/-- Flatten both polarities into one list of settlements per round.
Every live label pays for one scan, and occurs exactly once as a settlement. -/
theorem scans (rounds : List (List α)) (ground : List α)
    (live : List α → Nat) (price : α → Nat)
    (once : rounds.flatten.Perm ground)
    (pay : ∀ s ∈ rounds, live s ≤ (s.map price).sum) :
    (rounds.map live).sum ≤ (ground.map price).sum := by
  have same {a b : List Nat} (h : a.Perm b) : a.sum = b.sum := by
    induction h with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp [Nat.add_left_comm]
    | trans _ _ h g => exact h.trans g
  rw [← same (once.map price)]
  clear once
  induction rounds with
  | nil => simp
  | cons s t ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append, List.sum_append]
    exact Nat.add_le_add (pay s (by simp)) (ih fun u h => pay u (by simp [h]))

end LinearMatroid.PrefixRows
