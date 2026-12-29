import LinearMatroid.SealForest
import LinearMatroid.PrefixForest

/-! Terminal projection and the comparison-code budget in ANCHORED_FOREST.md. -/
namespace LinearMatroid.AnchoredForest
open SealForest
variable {α : Type}

/-- If a dropped edge has both ends attached to anchors, a path either
survives or both its ends still have anchors. -/
theorem separate (F K : List (α × α)) (A : α → Prop)
    (skip : ∀ e ∈ F, Reach K e.1 e.2 ∨
      (∃ a, A a ∧ Reach K e.1 a) ∧ (∃ b, A b ∧ Reach K e.2 b))
    {x y : α} (p : Reach F x y) :
    Reach K x y ∨ (∃ a, A a ∧ Reach K x a) ∧ (∃ b, A b ∧ Reach K y b) := by
  induction p with
  | refl => exact .inl (.refl _)
  | edge h => exact skip _ h
  | symm _ ih =>
    rcases ih with h | ⟨a,b⟩
    exact .inl h.symm
    exact .inr ⟨b,a⟩
  | trans _ _ ih ij =>
    rcases ih with h | ⟨a,b⟩ <;> rcases ij with k | ⟨c,d⟩
    · exact .inl (h.trans k)
    · obtain ⟨z,hz,pz⟩ := c
      exact .inr ⟨⟨z,hz,h.trans pz⟩,d⟩
    · obtain ⟨z,hz,pz⟩ := b
      exact .inr ⟨a,⟨z,hz,k.symm.trans pz⟩⟩
    · exact .inr ⟨a,d⟩

/-- At any resolution, projecting all edges preserves terminal
connectivity exactly if every projected edge lifts back to a path. -/
theorem project (F K : List (α × α)) (r : α → α)
    (send : ∀ e ∈ F, r e.1 = r e.2 ∨ (r e.1,r e.2) ∈ K)
    (lift : ∀ e ∈ K, Reach F e.1 e.2)
    {x y : α} (hx : r x = x) (hy : r y = y) :
    Reach F x y ↔ Reach K x y := by
  constructor
  · intro p
    suffices Reach K (r x) (r y) by rwa [hx,hy] at this
    clear hx hy
    induction p with
    | refl => exact .refl _
    | edge h =>
      rcases send _ h with eq | mem
      · rw [eq]; exact .refl _
      · exact .edge (e := (_, _)) mem
    | symm _ ih => exact ih.symm
    | trans _ _ ih ij => exact ih.trans ij
  · intro p
    clear hx hy
    induction p with
    | refl => exact .refl _
    | edge h => exact lift _ h
    | symm _ ih => exact ih.symm
    | trans _ _ ih ij => exact ih.trans ij

/-- A seed in each surviving component and the edge parities uniquely
determine the next bit on every terminal. -/
theorem decode (F : List (α × α)) (u v : α → Bool)
    (same : ∀ e ∈ F, (u e.1 = u e.2) ↔ (v e.1 = v e.2))
    {x y : α} (p : Reach F x y) (seed : u y = v y) : u x = v x := by
  suffices u x = v x ↔ u y = v y from this.mpr seed
  clear seed
  induction p with
  | refl => exact Iff.rfl
  | @edge e h =>
    have := same e h
    cases hu : u e.1 <;> cases hv : v e.1 <;> cases hw : u e.2 <;>
      cases ht : v e.2 <;> simp_all
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij

/-- With a permanent separate component for each anchor, the number
of absent edges is exactly the increase in unanchored components. -/
theorem cuts [DecidableEq α] (V : List α) (nd : V.Nodup) (F : List (α × α))
    (ends : ∀ e ∈ F, e.1 ∈ V ∧ e.2 ∈ V) (ac : Acyclic F)
    (live : α × α → Bool) :
    ∃ r s : α → α,
      (∀ x y, Reach F x y ↔ r x = r y) ∧
      (∀ x y, Reach (F.filter live) x y ↔ s x = s y) ∧
      V.countP (fun x => decide (r x = x)) + F.countP (fun e => !live e) =
        V.countP (fun x => decide (s x = x)) := by
  obtain ⟨r,hr,_,_,a⟩ := exists_rep V nd F ends ac
  obtain ⟨s,hs,_,_,b⟩ := exists_rep V nd (F.filter live)
    (fun e h => ends e (List.mem_filter.mp h).1) (ac.filter live)
  refine ⟨r,s,hr,hs,?_⟩
  have eq : F.countP (fun e => !live e) + (F.filter live).length = F.length := by
    clear a b hr hs ends ac
    induction F with
    | nil => rfl
    | cons e l ih => cases h : live e <;> simp [h] <;> omega
  omega

def toll (H : Nat) (ss : List Nat) := (ss.map (fun s => H - s)).sum

theorem step (H : Nat) (ss : List Nat) :
    toll (H+1) ss = toll H ss + ss.countP (fun s => decide (s ≤ H)) := by
  unfold toll
  induction ss with
  | nil => rfl
  | cons s l ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons,decide_eq_true_eq]
    split <;> omega

/-- Unary ones and seed bits. The final boundary costs at most one
extra bit per edge. Delimiters and parities are separate fixed costs. -/
theorem budget (H : Nat) (ss : List Nat) (c : Nat → Nat)
    (pay : ∀ d < H, ss.countP (fun s => decide (s < d)) ≤ c d) :
    toll H ss + ((List.range H).map c).sum ≤
      ss.length + 2 * ((List.range H).map c).sum := by
  have aux : toll H ss ≤ ss.length + ((List.range H).map c).sum := by
    cases H with
    | zero => simp [toll,List.map_const']
    | succ k =>
      rw [step]
      have last := List.countP_le_length (l := ss) (p := fun s => decide (s ≤ k))
      suffices toll k ss ≤ ((List.range (k+1)).map c).sum by omega
      clear last
      induction k with
      | zero => simp [toll,List.map_const']
      | succ k ih =>
        have h := pay (k+1) (by omega)
        simp only [Nat.lt_succ_iff] at h
        have prev := ih (fun d hd => pay d (by omega))
        rw [step,List.range_succ,List.map_append,List.sum_append]
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        omega
  omega

/-- Each oriented edge records (child depth, separation depth).
A charge occurs only when the child is still active after the edge dies. -/
def bill (k : Nat) (es : List (Nat × Nat)) : Nat :=
  (es.map (fun e => min k e.1 - (e.2 + 1))).sum

theorem advance (k : Nat) (es : List (Nat × Nat)) :
    bill (k+1) es = bill k es +
      es.countP (fun e => decide (e.2 < k ∧ k < e.1)) := by
  unfold bill
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons,decide_eq_true_eq]
    split <;> omega

theorem variableBudget (H : Nat) (es : List (Nat × Nat)) (c : Nat → Nat)
    (bounded : ∀ e ∈ es, e.1 ≤ H)
    (pay : ∀ d < H, es.countP (fun e => decide (e.2 < d ∧ d < e.1)) ≤ c d) :
    (es.map (fun e => e.1 - min e.1 e.2)).sum ≤
      es.length + ((List.range H).map c).sum := by
  have cost : bill H es ≤ ((List.range H).map c).sum := by
    clear bounded
    induction H with
    | zero => simp [bill,List.map_const']
    | succ k ih =>
      have prev := ih (fun d hd => pay d (by omega))
      have last := pay k (by omega)
      rw [advance,List.range_succ,List.map_append,List.sum_append]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
  apply Nat.le_trans _ (Nat.add_le_add_left cost es.length)
  clear cost pay
  unfold bill
  induction es with
  | nil => simp
  | cons e es ih =>
    have := bounded e (by simp)
    have prev := ih (fun a ha => bounded a (by simp [ha]))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

end LinearMatroid.AnchoredForest
