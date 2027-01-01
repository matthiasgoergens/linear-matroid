import LinearMatroid.CollisionPartition

/-! Exact projections on disjoint parts. Coalesce all contaminated
parents in the proof, even when the algorithm never queries this set. -/
namespace LinearMatroid.CollisionWave
open Classical CollisionPartition
noncomputable section
variable {α β γ : Type}

def num (xs : List α) (p : α → Prop) := (xs.filter fun x => decide (p x)).length

theorem add (xs : List α) (p q : α → Prop) :
    num xs (fun x => p x ∨ q x) + num xs (fun x => p x ∧ q x) =
    num xs p + num xs q := by
  unfold num
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases u : p x <;> by_cases v : q x <;> simp [u,v] at ih ⊢ <;> omega

theorem mono (xs : List α) {p q : α → Prop} (h : ∀ x, p x → q x) :
    num xs p ≤ num xs q := by
  unfold num
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    by_cases u : p x
    · simp [u,h x u,ih]
    · by_cases v : q x <;> simp [u,v] <;> omega

/-- old = union of the marked parents' original answers,
big = answer on their union, free = untouched parent answers. -/
theorem leakage (xs : List α) (old big free : α → Prop) (r e : Nat)
    (covered : r ≤ num xs (fun x => old x ∨ free x) + e)
    (nest : ∀ x, old x → big x)
    (budget : num xs big + num xs free ≤ r) :
    num xs (fun x => big x ∧ free x) ≤ e := by
  have grow := mono xs (p := fun x => old x ∨ free x)
    (q := fun x => big x ∨ free x) (fun x h => Or.imp (nest x) id h)
  have := add xs big free
  omega

theorem distinct (xs : List β) (f : β → α) (nd : xs.Nodup)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons]
    obtain ⟨fresh,n⟩ := List.nodup_cons.mp nd
    refine ⟨?_,ih n (fun a ha b hb => inj a (by simp [ha]) b (by simp [hb]))⟩
    intro m
    obtain ⟨z,hz,e⟩ := List.mem_map.mp m
    exact fresh ((inj z (by simp [hz]) x (by simp) e) ▸ hz)

/-- A witness in the leaking intersection pays for at most one
untouched parent. The bound has no factor for the size of a parent. -/
theorem wave (xs : List α) (full : ∀ x, x ∈ xs) (old big free : α → Prop)
    (r e : Nat) (covered : r ≤ num xs (fun x => old x ∨ free x) + e)
    (nest : ∀ x, old x → big x) (budget : num xs big + num xs free ≤ r)
    (new : List β) (nd : new.Nodup) (w : β → α) (env : β → α → Prop)
    (unique : ∀ i ∈ new, ∀ j ∈ new, ∀ x, env i x → env j x → i = j)
    (hit : ∀ i ∈ new, env i (w i) ∧ big (w i) ∧ free (w i)) :
    new.length ≤ e := by
  have h := distinct new w nd (by
    intro i a j b eq
    exact unique i a j b (w i) (hit i a).1 (eq.symm ▸ (hit j b).1))
  apply Nat.le_trans _ (leakage xs old big free r e covered nest budget)
  rw [← List.length_map (f := w)]
  apply h.length_le_of_subset
  intro x m
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
  exact List.mem_filter.mpr ⟨full _,by simpa using (hit i hi).2⟩

/-- A collision path out of an untouched parent must first use
a label shared with the contaminated envelope. -/
theorem safePath (out : γ → List α) (parent : γ → β)
    (bad : γ → Prop) (big : α → Prop) (env : β → α → Prop)
    (old : ∀ u, bad u → ∀ x ∈ out u, big x)
    (good : ∀ u, ¬bad u → ∀ x ∈ out u, env (parent u) x)
    (uniq : ∀ u v, ¬bad u → ¬bad v → ∀ x, env (parent u) x →
      env (parent v) x → parent u = parent v)
    {u v : γ} (start : ¬bad u) (clean : ∀ x, env (parent u) x → ¬big x)
    (path : Path out u v) : ¬bad v ∧ parent u = parent v := by
  induction path with
  | here => exact ⟨start,rfl⟩
  | @step a b prev x l r ih =>
    have h : env (parent u) x := ih.2.symm ▸ good a ih.1 x l
    have ok : ¬bad b := fun m => clean x h (old b m x r)
    exact ⟨ok,uniq u b start ok x h (good b ok x r)⟩

theorem accumulation (n : Nat → Nat) (e : Nat) (first : n 0 ≤ e)
    (step : ∀ t, n (t+1) ≤ n t + e) (t : Nat) : n t ≤ (t+1)*e := by
  induction t with
  | zero => simpa using first
  | succ t ih =>
    rw [Nat.succ_mul (t+1)]
    exact Nat.le_trans (step t) (Nat.add_le_add_right ih _)
/-- Each release answer has its part's size. All old answers survive
inside the new one. Only repeated positions need to be filled. -/
theorem residual (xs : List α) (union merged : α → Prop) (r : Nat)
    (nest : ∀ x, union x → merged x) (size : num xs merged = r) :
    num xs (fun x => merged x ∧ ¬union x) = r - num xs union := by
  have h := add xs union (fun x => merged x ∧ ¬union x)
  rw [show (fun x => union x ∨ merged x ∧ ¬union x) = merged by
        funext x; apply propext; have := nest x; grind,
      show (fun x => union x ∧ merged x ∧ ¬union x) = (fun _ => False) by
        funext x; simp; grind] at h
  have z : num xs (fun _ => False) = 0 := by simp [num]
  omega

theorem squares (costs : List Nat) (cap : Nat)
    (small : ∀ x ∈ costs, x ≤ cap) :
    (costs.map (fun x => x*x)).sum ≤ cap * costs.sum := by
  induction costs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right x (small x (by simp)))
      (ih (fun y p => small y (by simp [p])))

/-- Missing labels in a parent after global merging were already
missing in isolation, or were discovered after first contact. -/
theorem unpaid (xs : List α) (parent stop finish known : α → Prop)
    (sub : ∀ x, stop x → known x) (grow : ∀ x, stop x → finish x) :
    num xs (fun x => parent x ∧ ¬known x) ≤
    num xs (fun x => parent x ∧ ¬finish x) + (num xs finish - num xs stop) := by
  have h := residual xs stop finish _ grow rfl
  rw [← h]
  apply Nat.le_trans _ (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_of_eq (add xs (fun x => parent x ∧ ¬finish x)
      (fun x => finish x ∧ ¬stop x))))
  apply mono
  intro x h
  by_cases a : finish x
  · exact .inr ⟨a,fun b => h.2 (sub x b)⟩
  · exact .inl ⟨h.1,a⟩
end
end LinearMatroid.CollisionWave
