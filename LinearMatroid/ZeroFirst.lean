import LinearMatroid.MaskLayers

/-! Refining an equal-count layer by putting zeros first. All scans
use the original cheap tails within cells. -/
namespace LinearMatroid.ZeroFirst
open Classical Freeze LocalOrder MaskLayers
noncomputable section
variable {α : Type}

def inc (M : Rank α) (P D : Mask α) := M.r (join P D) - M.r P

def miss (M : Rank α) (xs : List α) (P D : Mask α) :=
  tally (fun x t => D x ∧ takeItem M allItems x t ∧ ¬ pick M P D x t) xs

def left (D A : Mask α) : Mask α := fun x => D x ∧ ¬ A x

def budget (M : Rank α) (P D : Mask α) (bits : List (Mask α)) :=
  load (fun A => inc M P (meet D A)) bits

def losses (M : Rank α) (xs : List α) (P D : Mask α) : List (Mask α) → Nat
  | [] => miss M xs P D
  | A::bits => losses M xs P (left D A) bits +
      losses M xs (join P (left D A)) (meet D A) bits

theorem count (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs) (P D : Mask α) :
    M.r P + tally (pick M P D) xs = M.r (join P D) := by
  have t := LocalOrder.total M P D xs
  rwa [show pool P D xs = join P D by funext x; simp [pool,join,seen,full]] at t

theorem moves (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (P D A : Mask α) :
    miss M xs P (left D A) + miss M xs (join P (left D A)) (meet D A) +
      inc M (join P (left D A)) (meet D A) ≤ miss M xs P D + inc M P (meet D A) := by
  have aux (ys : List α) :
      miss M ys P (left D A) + miss M ys (join P (left D A)) (meet D A) +
        tally (pick M (join P (left D A)) (meet D A)) ys ≤
      miss M ys P D + tally (pick M P (meet D A)) ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have l : left D A x → pick M P D x t → pick M P (left D A) x t :=
        fun a b => ⟨a,Rank.smaller (fun _ u => Or.imp id (fun v => ⟨v.1,v.2.1⟩) u) b.2⟩
      have r : pick M (join P (left D A)) (meet D A) x t → pick M P (meet D A) x t :=
        fun a => ⟨a.1,Rank.smaller (fun _ u => Or.imp Or.inl id u) a.2⟩
      have b : meet D A x → pick M P D x t → pick M P (meet D A) x t :=
        fun a u => ⟨a,Rank.smaller (fun _ v => Or.imp id (fun w => ⟨w.1,w.2.1⟩) v) u.2⟩
      have e : left D A x ↔ D x ∧ ¬ A x := Iff.rfl
      have f : meet D A x ↔ D x ∧ A x := Iff.rfl
      simp only [miss,tally] at *
      grind
  have := aux xs
  have := count M xs full P (meet D A)
  have := count M xs full (join P (left D A)) (meet D A)
  unfold inc
  omega

theorem divide (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (P D A : Mask α) (bits : List (Mask α)) :
    budget M P (left D A) bits + budget M (join P (left D A)) (meet D A) bits ≤
      budget M P D bits := by
  induction bits with
  | nil => exact Nat.le_refl _
  | cons B bits ih =>
    let T := join P (left D A)
    let Z := meet (left D A) B
    let O := meet (meet D A) B
    have h := dr M xs full (A := join P Z) (B := T)
      (fun _ u => Or.imp id (fun a => a.1) u) O
    rw [show join (join P Z) O = join P (meet D B) by
      funext x; simp only [join,Z,O,meet,left]; grind] at h
    have := count M xs full T O
    have := count M xs full P Z
    have step : inc M P Z + inc M T O ≤ inc M P (meet D B) := by unfold inc; omega
    change inc M P Z + budget M P (left D A) bits +
      (inc M T O + budget M T (meet D A) bits) ≤ inc M P (meet D B) + budget M P D bits
    unfold T at *
    omega

theorem layer (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (P D : Mask α) (bits : List (Mask α)) (j : Nat)
    (freq : ∀ x, D x → j ≤ hits bits x) :
    losses M xs P D bits + j * inc M P D ≤ miss M xs P D + budget M P D bits := by
  induction bits generalizing j P D with
  | nil =>
    have z : j * inc M P D = 0 := by
      by_cases h : j = 0
      · simp [h]
      have e : join P D = P := by
        funext x
        have := freq x
        simp only [hits] at this
        unfold join
        grind
      simp [inc,e]
    rw [z,losses,Nat.add_zero]
    omega
  | cons A bits ih =>
    let Z := left D A
    let O := meet D A
    let T := join P Z
    have l := ih P Z j (by
      intro x h
      simpa [hits,h.2] using freq x h.1)
    have r := ih T O (j-1) (by
      intro x h
      have u := freq x h.1
      simp only [hits,ite_eq_left h.2] at u
      omega)
    have e : inc M P D = inc M P Z + inc M T O := by
      have u := count M xs full P Z
      have v := count M xs full T O
      rw [show join T O = join P D by funext x; simp only [T,O,Z,left,meet,join]; grind] at v
      unfold inc
      rw [show join T O = join P D by funext x; simp only [T,O,Z,left,meet,join]; grind]
      unfold T at *
      omega
    have a := Nat.mul_le_mul_right (inc M T O) (show j ≤ j-1+1 by omega)
    rw [Nat.add_mul,Nat.one_mul] at a
    rw [losses,e,Nat.mul_add]
    change _ ≤ miss M xs P D + (inc M P O + budget M P D bits)
    have b := divide M xs full P D A bits
    have c := moves M xs full P D A
    unfold T O Z at *
    omega

def wins (M : Rank α) (xs : List α) (A : Mask α) :=
  tally (fun x t => A x ∧ takeItem M allItems x t) xs

theorem initial (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (P D : Mask α) (sep : ∀ x, D x → ¬ P x) :
    miss M xs P D + wins M xs P ≤ M.r P := by
  let U := join P D
  have aux (ys : List α) :
      miss M ys P D + wins M ys P + tally (pick M P D) ys ≤ tally (takeItem M U) ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have a : P x ∨ D x → takeItem M allItems x t → takeItem M U x t :=
        fun h => restrict_take (fun _ _ => trivial) h
      have b : pick M P D x t → takeItem M U x t := by
        intro h
        refine ⟨.inr h.1,Rank.smaller ?_ h.2⟩
        intro y u
        exact Or.imp id (fun d => ⟨u.1,d⟩) u.2
      have c : pick M P D x t → D x := fun h => h.1
      have := sep x
      simp only [miss,wins,tally] at *
      grind
  have t := aux xs
  rw [greedy_rank,show seen U xs = join P D by funext x; simp [seen,full,U]] at t
  have := count M xs full P D
  omega

def group (bits : List (Mask α)) (j : Nat) : Mask α := fun x => hits bits x = j

def stage (M : Rank α) (xs : List α) (bits : List (Mask α)) (j : Nat) :=
  losses M xs (level bits (j+1)) (group bits j) bits

def below (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => below f j + f j

theorem stages (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (bits : List (Mask α)) (m : Nat) :
    below (stage M xs bits) m + total (fun j => wins M xs (level bits j)) m ≤
      below (fun j => budget M (level bits (j+1)) (group bits j) bits) m +
      m * M.r (level bits m) := by
  induction m with
  | zero => simp [below,MaskLayers.total]
  | succ j ih =>
    let P := level bits (j+1)
    let D := group bits j
    have l := layer M xs full P D bits j (by intro x h; exact Nat.le_of_eq (Eq.symm h))
    have t := initial M xs full P D (by intro x; unfold P D group level; omega)
    have c := count M xs full P D
    have e : join P D = level bits j := by
      funext x; simp only [P,D,level,join,group]; grind
    unfold inc at l
    rw [e,Nat.mul_sub] at l
    rw [e] at c
    have a := Nat.mul_le_mul_left j (show M.r P ≤ M.r (level bits j) by omega)
    rw [below,MaskLayers.total,below,Nat.succ_mul]
    unfold stage at ih ⊢
    unfold P D at *
    omega

theorem slice (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (bits masks : List (Mask α)) (m : Nat) :
    below (fun j => budget M (level bits (j+1)) (group bits j) masks) m +
      load (fun a => M.r (meet (level bits m) a)) masks ≤ load M.r masks := by
  induction m with
  | zero =>
    have e : (fun a => M.r (meet (level bits 0) a)) = M.r := by
      funext a; congr 1; funext x; simp [meet,level]
    rw [below,e,Nat.zero_add]; exact Nat.le_refl _
  | succ j ih =>
    let P := level bits (j+1)
    let D := group bits j
    have t : budget M P D masks + load (fun a => M.r (meet P a)) masks ≤
        load (fun a => M.r (meet (level bits j) a)) masks := by
      clear ih
      induction masks with
      | nil => exact Nat.le_refl _
      | cons a rest h =>
        have u := dr M xs full (A := meet P a) (B := P) (fun _ v => v.1) (meet D a)
        rw [show join (meet P a) (meet D a) = meet (level bits j) a by
          funext x; simp only [join,P,D,meet,level,group]; grind] at u
        have := count M xs full P (meet D a)
        simp only [budget,load,List.map_cons,List.sum_cons,inc] at h ⊢
        omega
    rw [below]
    unfold P D at t
    omega

theorem multiplicity (M : Rank α) (xs : List α) (bits : List (Mask α)) :
    MaskLayers.total (fun j => wins M xs (level bits j)) (bits.length+1) =
      load (wins M xs) bits := by
  induction xs with
  | nil =>
    have z (m : Nat) : MaskLayers.total (fun j => wins M [] (level bits j)) m = 0 := by
      induction m <;> simp_all [MaskLayers.total,wins,tally]
    rw [z]
    clear z
    induction bits <;> simp_all [load,wins,tally]
  | cons x t ih =>
    have h : hits bits x ≤ bits.length := by
      clear ih
      induction bits with
      | nil => simp [hits]
      | cons a bs h => simp only [hits,List.length_cons]; split <;> omega
    have row (m : Nat) :
        MaskLayers.total (fun j => wins M (x::t) (level bits j)) m =
        MaskLayers.total (fun j => wins M t (level bits j)) m +
        if takeItem M allItems x t then min m (hits bits x) else 0 := by
      induction m with
      | zero => simp [MaskLayers.total]
      | succ m hm =>
        rw [MaskLayers.total, MaskLayers.total, hm]
        simp only [wins,tally,level]
        grind
    rw [row,ih,Nat.min_eq_right (by omega : hits bits x ≤ bits.length+1)]
    clear h row ih
    induction bits with
    | nil => simp [load,hits]
    | cons a bs h =>
      simp only [load,List.map_cons,List.sum_cons,hits,wins,tally] at h ⊢
      grind

/-- Total missed original winners, plus the number of mask incidences
of original winners, is at most the sum of the mask ranks. -/
theorem additive (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (bits : List (Mask α)) :
    below (stage M xs bits) (bits.length+1) + load (wins M xs) bits ≤ load M.r bits := by
  have a := stages M xs full bits (bits.length+1)
  rw [multiplicity, MaskLayers.top, M.zero, Nat.mul_zero] at a
  have b := slice M xs full bits bits (bits.length+1)
  omega

end
end LinearMatroid.ZeroFirst
