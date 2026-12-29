import LinearMatroid.FractionalProbes

/-! Unit probes from a least fixed point of two greedy scans. -/
namespace LinearMatroid.StableProbes
open Classical
noncomputable section
variable {α : Type}

abbrev Slots (α : Type) := α → Nat
abbrev Scan (α : Type) := Slots α → Mask α

def push (W : Scan α) (u : Slots α) : Slots α :=
  fun x => if W u x then u x + 1 else u x
def pull (H : Scan α) (v : Slots α) : Slots α :=
  fun x => if H v x then v x - 1 else v x
def Up (u v : Slots α) := ∀ x, u x ≤ v x
def Bounded (m : Nat) (u : Slots α) := ∀ x, u x ≤ m

/-- Moving other outsiders later cannot destroy a win at a fixed slot. -/
def Persists (W : Scan α) := ∀ u v, Up u v → ∀ x, u x = v x → W u x → W v x

theorem rankPersists (M : Rank α) (P : Slots α → α → Mask α)
    (shrinks : ∀ u v, Up u v → ∀ x, u x = v x → Sub (P v x) (P u x)) :
    Persists (fun u x => M.r (P u x) < M.r (add x (P u x))) :=
  fun u v le x e => Rank.smaller (shrinks u v le x e)

theorem monotone {W H : Scan α} (p : Persists W) (q : Persists (fun v y => ¬H v y))
    {u v : Slots α} (a : Up u v) :
    Up (pull H (push W u)) (pull H (push W v)) := by
  have b : Up (push W u) (push W v) := by
    intro x
    have := a x
    have h := p u v a x
    unfold push
    split <;> split <;> grind
  intro x
  have := b x
  have h := q _ _ b x
  unfold pull
  split <;> split <;> grind

theorem capped {W : Scan α} {m : Nat}
    (early : ∀ u, Bounded m u → ∀ x, W u x → u x < m)
    {u : Slots α} (ok : Bounded m u) : Bounded m (push W u) := by
  intro x
  have := ok x
  have h := early u ok x
  unfold push
  split <;> grind

def budget (m : Nat) (xs : List α) (u : Slots α) :=
  (xs.map fun y => m - u y).sum

theorem spend {m : Nat} (xs : List α) {u v : Slots α} (ok : Bounded m v)
    (le : Up u v) (x : α) (lt : u x < v x) :
    budget m xs v + (if x ∈ xs then 1 else 0) ≤ budget m xs u := by
  induction xs with
  | nil => simp [budget]
  | cons y ys ih =>
    have := ok y
    have := le y
    simp only [budget,List.map_cons,List.sum_cons,List.mem_cons] at *
    by_cases e : x = y
    · subst y; simp; omega
    simp only [e,false_or]
    omega

theorem least (xs : List α) (full : ∀ x, x ∈ xs) (m : Nat) (F : Slots α → Slots α)
    (mono : ∀ u v, Up u v → Up (F u) (F v))
    (cap : ∀ u, Bounded m u → Bounded m (F u)) :
    ∃ u, Bounded m u ∧ F u = u ∧ ∀ v, Up (F v) v → Up u v := by
  suffices ∀ n u, budget m xs u ≤ n → Bounded m u → Up u (F u) →
      (∀ v, Up (F v) v → Up u v) →
      ∃ w, Bounded m w ∧ F w = w ∧ ∀ v, Up (F v) v → Up w v by
    exact this _ (fun _ => 0) (Nat.le_refl _) (fun _ => Nat.zero_le _)
      (fun _ => Nat.zero_le _) (fun _ _ _ => Nat.zero_le _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u bn ok up bound
    by_cases e : ∃ x, u x < F u x
    · obtain ⟨x,h⟩ := e
      have b := spend xs (cap u ok) up x h
      simp only [full x,ite_true] at b
      exact ih (budget m xs (F u)) (by omega) (F u) (Nat.le_refl _)
        (cap _ ok) (mono _ _ up) fun v hv y =>
          Nat.le_trans (mono _ _ (bound v hv) y) (hv y)
    exact ⟨u,ok,funext fun x => Nat.le_antisymm
      (Nat.le_of_not_gt fun h => e ⟨x,h⟩) (up x),bound⟩


theorem stable (xs : List α) (full : ∀ x, x ∈ xs) (m : Nat) (W H : Scan α)
    (p : Persists W) (q : Persists (fun v y => ¬H v y))
    (early : ∀ u, Bounded m u → ∀ x, W u x → u x < m)
    (late : ∀ u, Bounded m u → ∀ x, H u x → 0 < u x) :
    ∃ u, Bounded m u ∧ H (push W u) = W u ∧
      ∀ v, Up (pull H (push W v)) v → Up u v := by
  obtain ⟨u,ok,fixed,low⟩ := least xs full m (fun u => pull H (push W u))
    (fun _ _ a => monotone p q a) (fun u hu x =>
      Nat.le_trans (show pull H (push W u) x ≤ push W u x by unfold pull; split <;> omega)
        (capped early hu x))
  refine ⟨u,ok,?_,low⟩
  funext x
  have h : pull H (push W u) x = u x := congrFun fixed x
  have a := late _ (capped early ok) x
  unfold pull at h
  by_cases b : H (push W u) x <;> by_cases c : W u x <;>
    simp only [b,c,ite_true,ite_false] at h ⊢ <;>
    simp only [push,c,ite_true,ite_false] at h <;> grind [push]

theorem count {S T : Mask α} (xs : List α) (le : Sub S T) :
    sizeOfMask S xs ≤ sizeOfMask T xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have := le x
    unfold sizeOfMask at *
    simp only [tally]
    grind

/-- An update may take any nonempty subset of the currently available
increments. The invariant also bounds every subsequent update. -/
theorem advance {F : Slots α → Slots α}
    (mono : ∀ u v, Up u v → Up (F u) (F v))
    {u v : Slots α} (lo : Up u v) (hi : Up v (F u))
    (bound : ∀ z, Up (F z) z → Up u z) :
    Up v (F v) ∧ ∀ z, Up (F z) z → Up v z :=
  ⟨fun x => Nat.le_trans (hi x) (mono u v lo x),
   fun z hz x => Nat.le_trans (hi x)
     (Nat.le_trans (mono u z (bound z hz) x) (hz x))⟩

/-- Any schedule of strict partial updates from zero can run for at
most the initial budget. Every terminal state is the least fixed point. -/
inductive Run (F : Slots α → Slots α) : Nat → Slots α → Prop
  | start : Run F 0 (fun _ => 0)
  | step {k u v} : Run F k u → Up u v → Up v (F u) →
      (∃ x, u x < v x) → Run F (k+1) v

theorem schedule (xs : List α) (full : ∀ x, x ∈ xs) (m : Nat) {F : Slots α → Slots α}
    (mono : ∀ u v, Up u v → Up (F u) (F v))
    (cap : ∀ u, Bounded m u → Bounded m (F u))
    {k : Nat} {u : Slots α} (run : Run F k u) :
    Bounded m u ∧ Up u (F u) ∧ (∀ z, Up (F z) z → Up u z) ∧
      budget m xs u + k ≤ budget m xs (fun _ => 0) := by
  induction run with
  | start => exact ⟨fun _ => Nat.zero_le _,fun _ => Nat.zero_le _,
      fun _ _ _ => Nat.zero_le _,Nat.le_refl _⟩
  | @step k u v _ lo hi inc ih =>
    obtain ⟨ok,_,below,cost⟩ := ih
    obtain ⟨up,low⟩ := advance mono lo hi below
    have ok' : Bounded m v := fun x => Nat.le_trans (hi x) (cap u ok x)
    refine ⟨ok',up,low,?_⟩
    obtain ⟨x,hx⟩ := inc
    have h := spend xs ok' lo x hx
    simp only [full x,ite_true] at h
    omega

theorem sameSize (xs : List α) (full : ∀ x, x ∈ xs) (m : Nat) (W H : Scan α)
    (p : Persists W) (q : Persists (fun v y => ¬H v y))
    (early : ∀ u, Bounded m u → ∀ x, W u x → u x < m)
    (late : ∀ u, Bounded m u → ∀ x, H u x → 0 < u x)
    (left : ∀ u s, Bounded m u → Bounded m s →
      sizeOfMask (fun x => W u x ∧ s x ≤ u x) xs ≤ sizeOfMask (W s) xs)
    (right : ∀ u s, Bounded m u → Bounded m s →
      sizeOfMask (fun x => H u x ∧ u x ≤ s x) xs ≤ sizeOfMask (H s) xs) :
    ∃ t, ∀ v, Bounded m v → H (push W v) = W v → sizeOfMask (W v) xs = t := by
  obtain ⟨u,ok,fixed,low⟩ := stable xs full m W H p q early late
  refine ⟨sizeOfMask (W u) xs,?_⟩
  intro v hv eq
  have uv : Up u v := by
    apply low
    intro x
    unfold pull
    rw [eq]
    unfold push
    split <;> grind
  apply Nat.le_antisymm
  · exact Nat.le_trans (count xs (fun x h => ⟨h,uv x⟩)) (left v u hv ok)
  · have h := right _ _ (capped early ok) (capped early hv)
    rw [fixed,eq] at h
    refine Nat.le_trans (count xs ?_) h
    intro x hx
    refine ⟨hx,?_⟩
    have := uv x
    have := p u v uv x
    unfold push
    split <;> split <;> grind

theorem pack (xs : List α) (full : ∀ x, x ∈ xs) (m gap : Nat) (W H : Scan α)
    (p : Persists W) (q : Persists (fun v y => ¬H v y))
    (early : ∀ u, Bounded m u → ∀ x, W u x → u x < m)
    (late : ∀ u, Bounded m u → ∀ x, H u x → 0 < u x)
    (width : ∀ u, Bounded m u → gap ≤ sizeOfMask (W u) xs + sizeOfMask (H u) xs)
    (left : ∀ u s, Bounded m u → Bounded m s →
      sizeOfMask (fun x => W u x ∧ s x ≤ u x) xs ≤ sizeOfMask (W s) xs)
    (right : ∀ u s, Bounded m u → Bounded m s →
      sizeOfMask (fun x => H u x ∧ u x ≤ s x) xs ≤ sizeOfMask (H s) xs) :
    ∃ (J : Mask α) (i : Slots α), gap ≤ 2 * sizeOfMask J xs ∧
      (∀ x, J x → 1 ≤ i x ∧ i x ≤ m) ∧
      ∀ s, Bounded m s →
        sizeOfMask (fun x => J x ∧ s x < i x) xs ≤ sizeOfMask (W s) xs ∧
        sizeOfMask (fun x => J x ∧ i x ≤ s x) xs ≤ sizeOfMask (H s) xs := by
  obtain ⟨u,ok,eq,_⟩ := stable xs full m W H p q early late
  have v := capped early ok
  have a := right u (push W u) ok v
  rw [eq] at a
  have b : sizeOfMask (H u) xs ≤ sizeOfMask (W u) xs := by
    refine Nat.le_trans (count xs ?_) a
    intro x h
    exact ⟨h,by unfold push; split <;> omega⟩
  have := width u ok
  refine ⟨W u,push W u,by omega,fun x h => ⟨by simp [push,h],v x⟩,?_⟩
  intro s hs
  have r := right (push W u) s v hs
  rw [eq] at r
  refine ⟨Nat.le_trans (count xs ?_) (left u s ok hs),r⟩
  intro x h
  refine ⟨h.1,?_⟩
  simpa [push,h.1,Nat.lt_succ_iff] using h.2

end
end LinearMatroid.StableProbes

/-- Arithmetic of the two adversarial orders on a uniform matroid. -/
theorem LinearMatroid.StableProbes.uniformBound {m t i j : Nat}
    (range : i ≤ j) (pos : 0 < j) (few : t ≤ m)
    (cheap : j - 1 + t ≤ m) (dear : m ≤ m - t + i) :
    t ≤ (m + 1) / 2 := by omega
