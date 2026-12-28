import LinearMatroid.HalfVotes

/-! Vote using a basis saturating the known tight cuts. -/
namespace LinearMatroid.FaceVotes
open Classical Freeze LocalOrder HalfVotes
variable {α : Type}

def Closed (T : Mask (Mask α)) (w : α → Nat) (Q : Mask α) :=
  ∀ x y, Q x → edge T w x y → Q y

/-- Every closed prediction contains at least its face rank in genuine
winners. Use a basis in the face maximising its intersection with Q.
Support arcs at this basis respect all tight cuts. -/
theorem certificate (M K : Rank α) (T : Mask (Mask α)) (w : α → Nat)
    (Q B : Mask α) (support : α → Mask α)
    (ins : ∀ y b, support y b → B b)
    (span : ∀ y, M.r (add y (support y)) ≤ M.r (support y))
    (arcs : ∀ y b, support y b → ∀ U, T U → U y → U b)
    (xs : List α) (full : ∀ x, x ∈ xs)
    (order : ∀ x t, (x::t) <:+ xs → ∀ y ∈ t, ∀ b, b ∉ t → w y < w b)
    (basis : M.r (fun b => B b ∧ ¬Q b) + sizeOfMask (fun x => B x ∧ Q x) xs = M.r B)
    (maximal : ∀ C, Sub B C → M.r C = M.r B)
    (attain : K.r Q = sizeOfMask (fun x => B x ∧ Q x) xs)
    (closed : Closed T w Q) :
    K.r Q ≤ tally (fun x t => Q x ∧ takeItem M allItems x t) xs := by
  rw [attain]
  apply gain M B Q support ins span xs full _ basis maximal
  intro x t suf y mem out b supp qb
  exact Classical.byContradiction fun no =>
    out (closed b y qb ⟨order x t suf y mem b no,arcs y b supp⟩)

/-- A tight face is a direct sum across each defining cut. -/
def Separate (K : Rank α) (U : Mask α) :=
  ∀ X : Mask α, K.r X = K.r (fun i => X i ∧ U i) + K.r (fun i => X i ∧ ¬U i)

theorem independentStep (K : Rank α) (U X : Mask α) (x y : α)
    (sep : Separate K U) (diff : ¬(U x ↔ U y)) :
    K.r (add x (add y X)) + K.r X = K.r (add y X) + K.r (add x X) := by
  rw [sep (add x (add y X)),sep X,sep (add y X),sep (add x X)]
  have keep (a : α) (Z V : Mask α) (h : ¬V a) :
      (fun i => add a Z i ∧ V i) = (fun i => Z i ∧ V i) := by
    funext i; simp only [add]; grind
  by_cases ux : U x
  · have uy : ¬ U y := by grind
    rw [keep y X U uy,keep x _ (fun i => ¬U i) (by simp [ux]),
      keep x X (fun i => ¬U i) (by simp [ux]),
      show (fun i => add x (add y X) i ∧ U i) = (fun i => add x X i ∧ U i) by
        funext i; simp only [add]; grind]
    omega
  · have uy : U y := by grind
    rw [keep x _ U ux,keep x X U ux,keep y X (fun i => ¬U i) (by simp [uy]),
      show (fun i => add x (add y X) i ∧ ¬U i) = (fun i => add x X i ∧ ¬U i) by
        funext i; simp only [add]; grind]
    omega

/-- On a sample with no improving arrows the face increments are
independent of the other sampled labels, even over a fixed context. -/
theorem isolated (K : Rank α) (T : Mask (Mask α)) (w : α → Nat)
    (inj : ∀ x y, w x = w y → x = y)
    (sep : ∀ U, T U → Separate K U) (S P : Mask α)
    (stable : ∀ x y, S x → S y → ¬edge T w x y)
    (x : α) (sx : S x) (ys : List α)
    (others : ∀ y ∈ ys, S y ∧ y ≠ x) :
    K.r (add x (pool P allItems ys)) + K.r P =
      K.r (pool P allItems ys) + K.r (add x P) := by
  induction ys with
  | nil => rw [show pool P allItems [] = P by funext i; simp [pool,seen],Nat.add_comm]
  | cons y t ih =>
    obtain ⟨sy,ne⟩ := others y (by simp)
    specialize ih fun z h => others z (by simp [h])
    have witness : ∃ U, T U ∧ ¬(U x ↔ U y) := by
      apply Classical.byContradiction
      intro bad
      have eq : ∀ U, T U → (U x ↔ U y) := fun U h =>
        Classical.byContradiction (fun a => bad ⟨U,h,a⟩)
      rcases Nat.lt_trichotomy (w x) (w y) with h|h|h
      · exact stable y x sy sx ⟨h,fun U u => (eq U u).mp⟩
      · exact ne (inj y x h.symm)
      · exact stable x y sx sy ⟨h,fun U u => (eq U u).mpr⟩
    obtain ⟨U,tu,diff⟩ := witness
    have := independentStep K U (pool P allItems t) x y (sep U tu) diff
    rw [show pool P allItems (y::t) = add y (pool P allItems t) by
      funext i; simp [pool,seen,add,allItems]; grind]
    omega

/-- Sample has f full and f empty labels, w split labels. Choose
all full labels and j splits. The opposite mask has w-j splits in
addition to the p positive frozen votes. -/
theorem bonus (n r s f w j p q kQ kL errors : Nat)
    (balanced : n = 2*r) (sample : s = 2*f+w)
    (incl : q = p+f+j) (gain : kQ = kL+f+j)
    (half : p+w ≤ 2*kL+j) (charge : errors + 2*kQ ≤ r+q) :
    2*errors+s+w ≤ n := by omega

/-- The successors of unblocked positive labels give a closed prediction.
An unblocked negative label cannot be reached even indirectly. -/
def extend (e : α → α → Prop) (Y : Mask α) : Mask α :=
  fun x => Y x ∨ ∃ y, Y y ∧ e y x

theorem complete (T : Mask (Mask α)) (w : α → Nat) (Y N : Mask α)
    (disjoint : ∀ x, Y x → ¬ N x)
    (avoid : ∀ x y, Y x → N y → ¬edge T w x y) :
    Closed T w (extend (edge T w) Y) ∧
    Sub Y (extend (edge T w) Y) ∧
    ∀ y, N y → ¬extend (edge T w) Y y := by
  refine ⟨?_,fun _ => Or.inl,?_⟩
  · intro x y hx xy
    right
    rcases hx with h | ⟨z,h,zx⟩
    · exact ⟨x,h,xy⟩
    · exact ⟨z,h,along zx xy⟩
  · rintro y hy (h|⟨x,h,a⟩)
    · exact disjoint _ h hy
    · exact avoid _ _ h hy a

/-- For any closed set the labels misclassified relative to the
public signs cover every positive-to-negative arrow. -/
theorem cover (T : Mask (Mask α)) (w : α → Nat) (Q : Mask α)
    (closed : Closed T w Q) (x y : α) (h : edge T w x y) : ¬ Q x ∨ Q y :=
  Classical.or_iff_not_imp_left.mpr fun hq => closed x y (Classical.byContradiction hq) h

/-- Only one partial bucket can introduce an error within an atom. -/
theorem bucket (exactRank assigned before after width : Nat)
    (a : before ≤ exactRank) (b : exactRank ≤ after)
    (c : before ≤ assigned) (d : assigned ≤ after)
    (h : after ≤ before + width) :
    2*exactRank ≤ 2*assigned + 2*width ∧
    2*assigned ≤ 2*exactRank + 2*width := by omega

end LinearMatroid.FaceVotes
