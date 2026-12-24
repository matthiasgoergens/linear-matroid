import LinearMatroid.Cover

/-! Exact circuit test for a nested quota projection. The prefix includes
the queried label. A circuit system is supplied by its family of masks. -/
namespace LinearMatroid.CircuitQuota
open Classical
noncomputable section
variable {α : Type}

def band (layer : α → Nat) (X : Mask α) (i j : Nat) : Mask α :=
  fun y => X y ∧ i < layer y ∧ layer y ≤ j

def wins (layer : α → Nat) (q : Nat → Nat) (E : List α) (X : Mask α) (x : α) :=
  ∃ i, i < layer x ∧ ∀ j, layer x ≤ j →
    q i + sizeOfMask (band layer X i j) E ≤ q j

def safe (layer : α → Nat) (q : Nat → Nat) (E : List α) (circuit : Mask α → Prop) :=
  ∀ X x, X x → wins layer q E X x → ∀ C, circuit C → C x → ¬ Sub C X

def test (layer : α → Nat) (q : Nat → Nat) (E : List α) (circuit : Mask α → Prop) :=
  ∀ C, circuit C → ∀ x, C x → (∀ y, C y → layer y ≤ layer x) →
    ∀ i, i < layer x → q (layer x) < q i + sizeOfMask (band layer C i (layer x)) E

theorem mono {X Y : Mask α} (h : Sub X Y) (E : List α) :
    sizeOfMask X E ≤ sizeOfMask Y E := by
  induction E with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    unfold sizeOfMask at *
    rw [tally,tally]
    have := @h x
    split <;> split <;> simp_all <;> omega

theorem top (layer : α → Nat) (C : Mask α) (E : List α) (x : α) (cx : C x) :
    ∃ z, C z ∧ layer x ≤ layer z ∧ ∀ y ∈ E, C y → layer y ≤ layer z := by
  induction E with
  | nil => exact ⟨x,cx,Nat.le_refl _,by simp⟩
  | cons a E ih =>
    obtain ⟨z,cz,hz,h⟩ := ih
    by_cases b : C a ∧ layer z < layer a
    · refine ⟨a,b.1,by omega,?_⟩
      intro y hy cy
      rcases List.mem_cons.mp hy with rfl | t
      · exact Nat.le_refl _
      · exact Nat.le_trans (h y t cy) (Nat.le_of_lt b.2)
    · refine ⟨z,cz,hz,?_⟩
      intro y hy cy
      rcases List.mem_cons.mp hy with rfl | t
      · exact Nat.le_of_not_lt (fun l => b ⟨cy,l⟩)
      · exact h y t cy

theorem criterion (layer : α → Nat) (q : Nat → Nat) (E : List α)
    (all : ∀ x, x ∈ E) (inc : ∀ i j, i ≤ j → q i ≤ q j)
    (circuit : Mask α → Prop) :
    safe layer q E circuit ↔ test layer q E circuit := by
  constructor
  · intro h C hc x cx last i hi
    apply Nat.lt_of_not_ge
    intro bad
    apply h C x cx _ C hc cx (fun _ a => a)
    refine ⟨i,hi,?_⟩
    intro j hj
    have eq : band layer C i j = band layer C i (layer x) := by
      funext y
      exact propext ⟨fun a => ⟨a.1,a.2.1,last y a.1⟩,
        fun a => ⟨a.1,a.2.1,Nat.le_trans a.2.2 hj⟩⟩
    rw [eq]
    exact Nat.le_trans bad (inc _ _ hj)
  · rintro h X x _ ⟨i,hi,w⟩ C hc cx sub
    obtain ⟨z,cz,hz,hmax⟩ := top layer C E x cx
    have b := h C hc z cz (fun y => hmax y (all y)) i (Nat.lt_of_lt_of_le hi hz)
    have s : Sub (band layer C i (layer z)) (band layer X i (layer z)) :=
      fun y a => ⟨sub y a.1,a.2⟩
    have := mono s E
    have := w _ hz
    omega

end
end LinearMatroid.CircuitQuota

namespace LinearMatroid.CircuitQuota

/-- An edge of length d encodes q j ≤ q i + d. Paths are built by
prepending one edge. -/
inductive Path (edge : Nat → Nat → Nat → Prop) : Nat → Nat → Nat → Prop where
  | stop (i) : Path edge i i 0
  | step {i j k d s} : edge i j d → Path edge j k s → Path edge i k (d+s)

theorem pathBound {edge : Nat → Nat → Nat → Prop} {q : Nat → Nat}
    (valid : ∀ i j d, edge i j d → q j ≤ q i + d)
    {i j s} (p : Path edge i j s) : q j ≤ q i + s := by
  induction p with
  | stop => omega
  | step e _ ih =>
    have := valid _ _ _ e
    omega

theorem greatest {edge : Nat → Nat → Nat → Prop} {dist : Nat → Nat}
    (reach : ∀ j, Path edge 0 j (dist j))
    (shortest : ∀ j s, Path edge 0 j s → dist j ≤ s) :
    dist 0 = 0 ∧ (∀ i j d, edge i j d → dist j ≤ dist i + d) ∧
    ∀ q : Nat → Nat, q 0 = 0 → (∀ i j d, edge i j d → q j ≤ q i + d) →
      ∀ j, q j ≤ dist j := by
  have append : ∀ {a i s}, Path edge a i s → ∀ j d, edge i j d → Path edge a j (s+d) := by
    intro a i s p
    induction p with
    | stop i =>
      intro j d h
      simpa using Path.step h (Path.stop j)
    | step e _ ih =>
      intro j d h
      rw [Nat.add_assoc]
      exact Path.step e (ih j d h)
  refine ⟨Nat.eq_zero_of_le_zero (shortest 0 0 (.stop 0)),?_,?_⟩
  · exact fun i j d h => shortest j _ (append (reach i) j d h)
  · intro q z h j
    simpa [z] using pathBound h (reach j)

end LinearMatroid.CircuitQuota

namespace LinearMatroid.CircuitQuota
open Classical
noncomputable section
variable {α : Type}

/-- A small circuit at the final layer bounds every universally safe quota. -/
theorem obstruction {layer : α → Nat} {q : Nat → Nat} {E : List α}
    {circuit : Mask α → Prop} (all : ∀ x, x ∈ E)
    (inc : ∀ i j, i ≤ j → q i ≤ q j) (zero : q 0 = 0)
    (h : safe layer q E circuit) {x : α} (last : ∀ y, layer y ≤ layer x)
    {C : Mask α} (hc : circuit C) (cx : C x) :
    q (layer x) < sizeOfMask C E := by
  have a : Sub (band layer C 0 (layer x)) C := fun _ e => e.1
  have b := mono a E
  by_cases pos : 0 < layer x
  · have t := (criterion layer q E all inc circuit).mp h C hc x cx (fun y _ => last y) 0 pos
    omega
  · have p : 0 < sizeOfMask C E := by
      have m := all x
      clear h all b
      induction E with
      | nil => simp at m
      | cons y ys ih =>
        unfold sizeOfMask at *
        rw [tally]
        split
        · omega
        · rename_i n
          rw [Nat.zero_add]
          exact ih ((List.mem_cons.mp m).resolve_left (fun e => n (e ▸ cx)))
    have : layer x = 0 := by omega
    rw [this,zero]
    exact p

theorem truncatedConnectivity {a b r k x y : Nat}
    (sum : r+k ≤ a+b) (cap : k ≤ r) (left : min k x ≤ a) (right : min k y ≤ b) :
    r + min (min k x) y ≤ min a r + min b r := by omega

end
end LinearMatroid.CircuitQuota
