import LinearMatroid.SoftOrder

/-! Two drains with opposite strict weight orders. The width of each
reported interval is the sum of its earlinesses in the two directions.
Total width is exactly the accumulated outstanding excess. -/
namespace LinearMatroid.ReportArea
open Offline SoftOrder

/-- One-based first report time, with an extra sentinel at the end. -/
def first (x : Nat) : List IDs → Nat
  | [] => 1
  | r::rs => if x ∈ r then 1 else first x rs + 1

def pos (xs : IDs) (w : Weight) (x : Nat) :=
  xs.countP (cheap w (w x + 1))

def gap (rs : List IDs) (i : Nat) := (rs.take i).flatten.length - i

def area (rs : List IDs) : Nat → Nat
  | 0 => 0
  | i+1 => area rs i + gap rs (i+1)

def width (n : Nat) (rs ss : List IDs) (x : Nat) :=
  n+1 - (first x rs + first x ss)

variable {xs : IDs} {rs ss : List IDs} {w v : Weight} {e f : Nat}

theorem first_le {x i : Nat} (hi : i ≤ rs.length) :
    first x rs ≤ i ↔ x ∈ (rs.take i).flatten := by
  induction rs generalizing i with
  | nil => simp at hi; simp [hi,first]
  | cons r rs ih =>
    cases i with
    | zero => simp [first]; split <;> omega
    | succ i =>
      have h : i ≤ rs.length := by simpa using hi
      by_cases hx : x ∈ r <;> simp [first,hx,ih h]

theorem early (d : Drain xs rs w e) {x : Nat} (hx : x ∈ xs) :
    first x rs ≤ pos xs w x := by
  have hi : pos xs w x ≤ xs.length := List.countP_le_length
  apply (first_le (d.steps.symm ▸ hi : pos xs w x ≤ rs.length)).mpr
  obtain ⟨zs,p,s,h⟩ := d.hard
  apply h _ hi
  have a := sorted_prefix s (w x + 1) (p.symm.subset hx) (Nat.lt_succ_self _)
  rw [p.countP_eq] at a
  exact a

/-- Number of labels already disclosed by a given time. -/
theorem seenCount (d : Drain xs rs w e) (nd : xs.Nodup)
    {i : Nat} (hi : i ≤ xs.length) :
    xs.countP (fun x => decide (first x rs ≤ i)) = (rs.take i).flatten.length := by
  have rle : i ≤ rs.length := by rw [d.steps]; exact hi
  have p := d.perm nd
  have parts := congrArg List.flatten (List.take_append_drop i rs)
  rw [List.flatten_append] at parts
  have no : ((rs.take i).flatten ++ (rs.drop i).flatten).Nodup := parts.symm ▸ d.distinct
  have a : ∀ x ∈ (rs.take i).flatten, decide (first x rs ≤ i) = true :=
    fun _ h => decide_eq_true ((first_le rle).mpr h)
  have b : ∀ x ∈ (rs.drop i).flatten, decide (first x rs ≤ i) ≠ true := by
    intro x hx h
    exact (List.nodup_append.mp no).2.2 x ((first_le rle).mp (of_decide_eq_true h)) x hx rfl
  rw [← p.countP_eq,← parts,List.countP_append,List.countP_eq_length.mpr a,
    List.countP_eq_zero.mpr b,Nat.add_zero]

private theorem sumTwin (xs : IDs) (a b c d : Nat → Nat)
    (h : ∀ x ∈ xs, a x + b x = c x + d x) :
    (xs.map a).sum + (xs.map b).sum = (xs.map c).sum + (xs.map d).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have := h x (by simp)
    simp only [List.map_cons,List.sum_cons]; omega

def mass (xs : IDs) (rs : List IDs) (k : Nat) :=
  (xs.map fun x => k+1-first x rs).sum

private theorem positive (x : Nat) (l : List IDs) : 1 ≤ first x l := by
  cases l <;> simp [first]; split <;> omega

private theorem start (xs : IDs) (rs : List IDs) : mass xs rs 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [mass,List.map_cons,List.sum_cons] at *
    have := positive x rs
    omega

private theorem step (xs : IDs) (rs : List IDs) (k : Nat) :
    mass xs rs (k+1) = mass xs rs k + xs.countP (fun x => decide (first x rs ≤ k+1)) := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    simp only [mass,List.map_cons,List.sum_cons,List.countP_cons,decide_eq_true_eq] at *
    split <;> omega

def tri : Nat → Nat
  | 0 => 0
  | i+1 => tri i + (i+1)

theorem areaMass (d : Drain xs rs w e) (nd : xs.Nodup)
    {k : Nat} (hk : k ≤ xs.length) :
    mass xs rs k = tri k + area rs k := by
  induction k with
  | zero => exact start _ _
  | succ k ih =>
    obtain ⟨zs,p,_,h⟩ := d.hard
    have le := List.Nodup.length_le_of_subset ((p.nodup_iff.mpr nd).take (i := k+1)) (h _ hk)
    rw [List.length_take,p.length_eq,Nat.min_eq_left hk] at le
    rw [step,seenCount d nd hk,ih (by omega),tri,area,gap]
    omega

/-- Strict order with the same tie-breaking reversed. -/
def opposite (xs : IDs) (w v : Weight) :=
  ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → (w x < w y ↔ v y < v x) ∧ w x ≠ w y

private theorem rankSum (nd : xs.Nodup) (opp : opposite xs w v) {x : Nat} (hx : x ∈ xs) :
    pos xs w x + pos xs v x = xs.length + 1 := by
  have gen (ys : IDs) (sub : ys ⊆ xs) (unique : ys.Nodup) :
      pos ys w x + pos ys v x = ys.length + (if x ∈ ys then 1 else 0) := by
    induction ys with
    | nil => simp [pos]
    | cons y ys ih =>
      obtain ⟨fresh,ud⟩ := List.nodup_cons.mp unique
      have h := ih (fun z hz => sub (List.mem_cons_of_mem _ hz)) ud
      have hy : y ∈ xs := sub (by simp)
      simp only [pos,List.countP_cons,cheap,decide_eq_true_eq,List.length_cons,List.mem_cons] at h ⊢
      by_cases eq : x = y
      · subst y
        simp [fresh] at h ⊢
        omega
      · obtain ⟨a,c⟩ := opp x hx y hy eq
        have d := (opp y hy x hx (Ne.symm eq)).1
        simp only [eq,false_or]
        split <;> split <;> omega
  simpa [hx] using gen xs (List.Subset.refl _) nd

theorem bracket (a : Drain xs rs w e) (b : Drain xs ss v f) (nd : xs.Nodup)
    (opp : opposite xs w v) {x : Nat} (hx : x ∈ xs) :
    first x rs ≤ pos xs w x ∧ pos xs w x ≤ xs.length + 1 - first x ss := by
  have := rankSum nd opp hx
  have := early b hx
  exact ⟨early a hx,by omega⟩

private theorem twiceTri (n : Nat) : tri n + tri n = n * (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tri,Nat.succ_mul,Nat.mul_succ n (n+1)]; omega

private theorem constant (xs : IDs) (n : Nat) : (xs.map fun _ => n).sum = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem identity (a : Drain xs rs w e) (b : Drain xs ss v f) (nd : xs.Nodup)
    (opp : opposite xs w v) :
    (xs.map (width xs.length rs ss)).sum = area rs xs.length + area ss xs.length := by
  have eq := sumTwin xs (fun x => xs.length+1-first x rs) (fun x => xs.length+1-first x ss)
    (width xs.length rs ss) (fun _ => xs.length + 1) (by
      intro x hx
      obtain ⟨h,i⟩ := bracket a b nd opp hx
      have := rankSum nd opp hx
      have := early b hx
      simp only [width]
      omega)
  change mass xs rs xs.length + mass xs ss xs.length = _ at eq
  rw [areaMass a nd (Nat.le_refl _),areaMass b nd (Nat.le_refl _),constant] at eq
  have := twiceTri xs.length
  omega

theorem area_le (a : Drain xs rs w e) {k : Nat} (hk : k ≤ xs.length) :
    area rs k ≤ k*e := by
  induction k with
  | zero => simp [area]
  | succ k ih =>
    have := a.excess _ hk
    specialize ih (by omega)
    rw [area,Nat.succ_mul,gap]
    omega

theorem total_width (a : Drain xs rs w e) (b : Drain xs ss v f) (nd : xs.Nodup)
    (opp : opposite xs w v) :
    (xs.map (width xs.length rs ss)).sum ≤ xs.length * (e+f) := by
  rw [identity a b nd opp,Nat.mul_add]
  exact Nat.add_le_add (area_le a (Nat.le_refl _)) (area_le b (Nat.le_refl _))

end LinearMatroid.ReportArea
