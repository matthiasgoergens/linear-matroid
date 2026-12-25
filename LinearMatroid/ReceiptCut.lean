import LinearMatroid.Repair
import LinearMatroid.LaminarScreen

/-! Sampling groups of targets. Sources are scanned even when their
groups are omitted. The order lists expensive labels first. -/
namespace LinearMatroid.ReceiptCut
open Classical LocalOrder Repair Freeze LaminarScreen
noncomputable section
variable {α ι : Type}

theorem charge (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (B A C : Mask α) (ba : Sub B A) (cb : Sub C B)
    (ind : sizeOfMask B xs = M.r B) (ci : sizeOfMask C xs = M.r C) :
    tally (fun x t => B x ∧ ¬takeItem M A x t ∧ ¬C x) xs ≤
      M.r (fun x => C x ∨ (A x ∧ ¬B x)) - M.r C := by
  let U : Mask α := fun x => C x ∨ (A x ∧ ¬B x)
  let L := fun x t => B x ∧ ¬takeItem M A x t ∧ ¬C x
  have h (ys : List α) :
      tally L ys + tally (pick M U B) ys + sizeOfMask C ys ≤ sizeOfMask B ys := by
    induction ys with
    | nil => simp [tally,sizeOfMask]
    | cons x t ih =>
      have w (p : pick M U B x t) : takeItem M A x t ∧ ¬C x := by
        refine ⟨⟨ba x p.1, Rank.smaller ?_ p.2⟩,?_⟩
        · rintro y ⟨m,a⟩
          by_cases b : B y
          · exact .inr ⟨m,b⟩
          exact .inl (.inr ⟨a,b⟩)
        intro c
        have e : add x (pool U B t) = pool U B t := by
          funext z; exact propext ⟨fun g => g.elim (fun eq => eq ▸ (show pool U B t x from .inl (.inl c))) id,Or.inr⟩
        have := p.2; rw [e] at this; omega
      have b : pick M U B x t → B x := And.left
      have u := cb x
      simp only [sizeOfMask,tally] at ih ⊢
      unfold L at *
      grind
  have eq : pool U B xs = A := by
    funext x; simp [pool,seen,U,full]; grind [Sub]
  have z := total M U B xs
  rw [eq] at z
  have := rankMono M xs full ba
  specialize h xs
  change tally L xs ≤ M.r U - M.r C
  omega

theorem losses (M : Rank α) (xs : List α) (B A : Mask α)
    (ind : sizeOfMask B xs = M.r B) (top : M.r (seen A xs) = M.r B) :
    tally (fun x t => B x ∧ ¬ takeItem M A x t) xs =
      tally (fun x t => ¬ B x ∧ takeItem M A x t) xs := by
  have h (ys : List α) :
      tally (fun x t => B x ∧ ¬takeItem M A x t) ys + tally (takeItem M A) ys =
      tally (fun x t => ¬ B x ∧ takeItem M A x t) ys + sizeOfMask B ys := by
    induction ys with
    | nil => rfl
    | cons x t ih =>
      simp only [sizeOfMask,tally] at *
      grind
  specialize h xs
  rw [greedy_rank] at h
  omega

def keep (G : α → ι) (B : Mask α) (S : Mask ι) : Mask α :=
  fun x => B x ∨ S (G x)

/-- The loss test cannot see any group still waiting for this source. -/
theorem blind (M : Rank α) (B : Mask α) (G : α → ι) (x : α) (t : List α)
    (bx : B x) (i : ι) (late : ∀ y ∈ t, ¬B y → G y ≠ i) (S : Mask ι) :
    takeItem M (keep G B (add i S)) x t = takeItem M (keep G B S) x t := by
  have eq : seen (keep G B (add i S)) t = seen (keep G B S) t := by
    funext y; simp only [seen,keep,add]; grind
  simp [takeItem,eq,keep,bx]

theorem unionBound (c : Nat) (is : List ι) (nd : is.Nodup)
    (f : Mask ι → Nat) (js : List ι) (sub : js ⊆ is)
    (free : ∀ i ∈ js, ∀ s, f (add i s) = f s) :
    (c+1) * massD c is (fun s => if ∃ i ∈ js, s i then f s else 0) ≤
      js.length * massD c is f := by
  induction js with
  | nil =>
    have z (l : List ι) : massD c l (fun _ => 0) = 0 := by
      induction l <;> simp_all [massD]
    simp [z]
  | cons i t ih =>
    specialize ih (fun _ h => sub (by simp [h])) (fun j m => free j (by simp [m]))
    have eq := coin c is nd i (sub (by simp)) f (free i (by simp))
    have h := mono c is (fun s => if ∃ j ∈ i::t, s j then f s else 0)
      (fun s => (if s i then f s else 0) + (if ∃ j ∈ t, s j then f s else 0))
      (by intro s; simp; grind)
    rw [plus] at h
    have := Nat.mul_le_mul_left (c+1) h
    rw [Nat.mul_add,← eq] at this
    rw [List.length_cons,Nat.succ_mul t.length]
    omega

def lost (M : Rank α) (B : Mask α) (G : α → ι) (s : Mask ι) (x : α) (t : List α) :=
  B x ∧ ¬takeItem M (keep G B s) x t

def hit (J : α → List ι) (s : Mask ι) (x : α) := ∃ i ∈ J x, s i

theorem exposed (M : Rank α) (B : Mask α) (G : α → ι) (J : α → List ι)
    (xs : List α) (is : List ι) (nd : is.Nodup) (c : Nat)
    (sub : ∀ x, J x ⊆ is) (deg : ∀ x, 2 * (J x).length ≤ c+1)
    (late : ∀ x t, (∃ a, xs = a ++ x::t) → B x → ∀ i ∈ J x, ∀ y ∈ t, ¬B y → G y ≠ i) :
    massD c is (fun s => tally (lost M B G s) xs) ≤
      2 * massD c is (fun s => tally (fun x t => lost M B G s x t ∧ ¬ hit J s x) xs) := by
  induction xs with
  | nil => exact Nat.le_mul_of_pos_left _ (by decide)
  | cons x t ih =>
    specialize ih (fun y u ⟨a,h⟩ => late y u ⟨x::a,by simp [h]⟩)
    let f := fun s => if lost M B G s x t then 1 else 0
    let g := fun s => @ite Nat (lost M B G s x t ∧ ¬hit J s x) (Classical.propDecidable _) 1 0
    have free (i) (m : i ∈ J x) (s) : f (add i s) = f s := by
      by_cases b : B x
      · simp only [f,lost,blind M B G x t b i (late x t ⟨[],rfl⟩ b i m) s]; congr 1
      simp [f,lost,b]
    have h := unionBound c is nd f (J x) (sub x) free
    have h' := Nat.le_trans (Nat.mul_le_mul_left 2 h)
      (by rw [← Nat.mul_assoc 2 (J x).length]; exact Nat.mul_le_mul_right _ (deg x))
    rw [Nat.mul_left_comm] at h'
    have z := Nat.le_of_mul_le_mul_left h' (Nat.succ_pos c)
    have e (s : Mask ι) : f s = (if ∃ i ∈ J x, s i then f s else 0) + g s := by
      by_cases p : hit J s x <;> simp [g,hit] at p ⊢ <;> simp [p,f] <;> grind
    have eq := congrArg (massD c is) (funext e)
    rw [plus] at eq
    simp only [tally,plus]
    unfold f g at eq
    unfold f at z
    omega

/-- The expected number of selected target winners is bounded by twice
the expected rank of selected targets over their required sources. -/
theorem cut (M : Rank α) (B : Mask α) (G : α → ι) (J : α → List ι)
    (xs : List α) (full : ∀ x, x ∈ xs) (is : List ι) (nd : is.Nodup) (c : Nat)
    (sub : ∀ x, J x ⊆ is) (deg : ∀ x, 2 * (J x).length ≤ c+1)
    (late : ∀ x t, (∃ a, xs = a ++ x::t) → B x → ∀ i ∈ J x, ∀ y ∈ t, ¬B y → G y ≠ i)
    (ind : sizeOfMask B xs = M.r B)
    (top : ∀ s, M.r (seen (keep G B s) xs) = M.r B)
    (src : ∀ s, Sub (hit J s) B)
    (ci : ∀ s, sizeOfMask (hit J s) xs = M.r (hit J s)) :
    massD c is (fun s => tally (fun x t => ¬B x ∧ takeItem M (keep G B s) x t) xs) ≤
      2 * massD c is (fun s =>
        M.r (fun x => hit J s x ∨ (keep G B s x ∧ ¬B x)) - M.r (hit J s)) := by
  have eq := funext (fun s => losses M xs B (keep G B s) ind (top s))
  rw [← eq]
  refine Nat.le_trans (exposed M B G J xs is nd c sub deg late) ?_
  apply Nat.mul_le_mul_left
  apply mono
  intro s
  have e : (fun x t => lost M B G s x t ∧ ¬hit J s x) =
      (fun x t => B x ∧ ¬takeItem M (keep G B s) x t ∧ ¬hit J s x) := by
    funext x t; simp [lost,and_assoc]
  rw [e]
  exact charge M xs full B _ _ (fun _ b => .inl b) (src s) ind (ci s)
end
end LinearMatroid.ReceiptCut
