import LinearMatroid.WitnessAnchors
import LinearMatroid.SwapQueries

/-! A batch induces local monotone predictors for the cut bits of
its victims. Complementary masks pay for their errors jointly. -/
namespace LinearMatroid.CutDecoding
open ChainRange RangeUnion AnchorRounds Classical
noncomputable section
variable {α : Type}

def gain (M : Rank α) (a b : α → Nat) (x : α) :=
  ¬win M (earlier a) x ∧ win M (earlier b) x

def slot (M : Rank α) (a b : α → Nat) (S : Mask α) :=
  mix a b (fun x => gain M a b x ∧ S x)

def off (S : Mask α) : Mask α := fun x => ¬S x

def dropBit (M : Rank α) (a b : α → Nat) (S : Mask α) (x : α) :=
  win M (earlier a) x ∧ ¬win M (earlier (slot M a b S)) x

def victim (M : Rank α) (a b : α → Nat) := dropBit M a b allItems

def error (M : Rank α) (a b : α → Nat) (S : Mask α) (x : α) :=
  victim M a b x ∧ ¬(S x ↔ dropBit M a b S x)

variable {p : Rel α} {a b : α → Nat} {M : Rank α}

/-- Only the new winners move. Other labels can only lose. -/
theorem change (early : ∀ x, b x ≤ a x) (S : Mask α) (x : α) :
    win M (earlier (slot M a b S)) x ↔
      (win M (earlier a) x ∧ ¬dropBit M a b S x) ∨ (gain M a b x ∧ S x) := by
  by_cases h : gain M a b x
  · have w := cube M early (fun z => gain M a b z ∧ S z) x h.1 h.2
    simp only [slot,w,h.1,h,false_and,false_or]
  have back : win M (earlier (slot M a b S)) x → win M (earlier a) x := by
    intro w
    refine Rank.smaller ?_ w
    intro y r
    have := early y
    unfold slot earlier mix at *
    grind
  unfold dropBit
  grind

theorem mono (early : ∀ x, b x ≤ a x) {S T : Mask α} (sub : Sub S T)
    (x : α) (d : dropBit M a b S x) : dropBit M a b T x := by
  have n : ¬gain M a b x := fun h => h.1 d.1
  refine ⟨d.1,fun h => d.2 (Rank.smaller ?_ h)⟩
  intro y r
  have := early y
  have := sub y
  unfold slot earlier mix at *
  grind

/-- Only the possible exchange neighbours which actually switch on
matter. Each victim may be tested with a different pair of masks. -/
theorem neighbour (early : ∀ x, b x ≤ a x)
    (ok : ∀ S, Ext p (earlier (slot M a b S)))
    (xs : List α) (ord : SwapComponents.order p xs) (full : ∀ z, z ∈ xs)
    {S T : Mask α} (x : α)
    (sub : ∀ y, SwapComponents.edge M p x y → gain M a b y → S y → T y)
    (d : dropBit M a b S x) : dropBit M a b T x := by
  let I : Mask α := fun z => S z ∧ T z
  have good (A : Mask α) : SwapComponents.valid p (slot M a b A) := by
    refine ⟨?_,fun _ _ h => (ok A).keep h⟩
    intro u v e
    apply Classical.byContradiction; intro ne
    have := (ok A).tot u v ne
    unfold earlier at this
    omega
  have n : ¬gain M a b x := fun h => h.1 d.1
  have same := SwapComponents.sufficient xs ord full (good S) (good I) x (by
    intro y e
    have := sub y e
    unfold slot mix I
    grind)
  exact mono early (S := I) (fun _ h => h.2) x ⟨d.1,mt same.mpr d.2⟩

theorem unavoidable (early : ∀ x, b x ≤ a x)
    (ok : ∀ S, Ext p (earlier (slot M a b S)))
    (xs : List α) (ord : SwapComponents.order p xs) (full : ∀ z, z ∈ xs)
    {S T : Mask α} (x : α) (v : victim M a b x) (s : S x) (t : ¬T x)
    (sub : ∀ y, SwapComponents.edge M p x y → gain M a b y → S y → T y) :
    error M a b S x ∨ error M a b T x := by
  by_cases d : dropBit M a b S x
  · exact .inr ⟨v,fun h => t (h.mpr (neighbour early ok xs ord full x sub d))⟩
  exact .inl ⟨v,fun h => d (h.mp s)⟩

theorem balance (early : ∀ x, b x ≤ a x) (S : Mask α) (xs : List α) :
    let w := fun T => earlier (slot M a b T)
    sizeOfMask (error M a b S) xs + sizeOfMask (error M a b (off S)) xs +
      2 * count M (w (off S)) S xs + count M (w S) allItems xs +
      count M (w allItems) allItems xs =
    2 * count M (w S) S xs + count M (w (off S)) allItems xs +
      count M (earlier a) allItems xs := by
  dsimp only
  induction xs with
  | nil => rfl
  | cons x l ih =>
    have left : dropBit M a b S x → victim M a b x :=
      mono early (fun _ _ => trivial) x
    have right : dropBit M a b (off S) x → victim M a b x :=
      mono early (fun _ _ => trivial) x
    have old : victim M a b x → win M (earlier a) x := fun d => d.1
    have dis : gain M a b x → ¬win M (earlier a) x := fun g => g.1
    simp only [count,sizeOfMask,tally] at ih ⊢
    simp only [change early (off S) x,change early S x,change early allItems x]
    unfold error victim off at *
    have yes : allItems x := trivial
    grind

theorem cost (early : ∀ x, b x ≤ a x) (start : Ext p (earlier a))
    (ok : ∀ S, Ext p (earlier (slot M a b S)))
    (xs : List α) (nd : xs.Nodup) (full : ∀ z, z ∈ xs)
    (S : Mask α) (r : Nat) (budget : span M p xs S r) :
    sizeOfMask (error M a b S) xs + sizeOfMask (error M a b (off S)) xs ≤ 2*r := by
  have h := balance (M := M) early S xs
  dsimp only at h
  rw [total M (ok S) nd full,total M (ok allItems) nd full,
    total M (ok (off S)) nd full,total M start nd full] at h
  have := budget _ _ (ok S) (ok (off S))
  omega


theorem volume (early : ∀ x, b x ≤ a x) (start : Ext p (earlier a))
    (finish : Ext p (earlier (slot M a b allItems)))
    (xs : List α) (nd : xs.Nodup) (full : ∀ z, z ∈ xs) :
    sizeOfMask (victim M a b) xs = WitnessAnchors.gains M (earlier a) (earlier b) xs := by
  suffices ∀ l : List α, sizeOfMask (victim M a b) l +
      count M (earlier (slot M a b allItems)) allItems l =
      WitnessAnchors.gains M (earlier a) (earlier b) l + count M (earlier a) allItems l by
    have h := this xs
    rw [total M start nd full,total M finish nd full] at h
    omega
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    have old : victim M a b x → win M (earlier a) x := fun d => d.1
    simp only [count,sizeOfMask,tally,WitnessAnchors.gains] at ih ⊢
    simp only [change early allItems x]
    unfold victim gain at *
    have yes : allItems x := trivial
    grind

def mistakes (x : α) (f : Mask α → Prop) (cuts : List (Mask α)) : Nat :=
  match cuts with
  | [] => 0
  | S::ss => (if S x ↔ f S then 0 else 1) +
      (if off S x ↔ f (off S) then 0 else 1) + mistakes x f ss

def bill (M : Rank α) (a b : α → Nat) (xs : List α) : List (Mask α) → Nat
  | [] => 0
  | S::ss => sizeOfMask (error M a b S) xs + sizeOfMask (error M a b (off S)) xs +
      bill M a b xs ss

theorem charge (xs : List α) (cuts : List (Mask α)) (k : Nat)
    (hard : ∀ x, victim M a b x → k ≤ mistakes x (fun S => dropBit M a b S x) cuts) :
    k * sizeOfMask (victim M a b) xs ≤ bill M a b xs cuts := by
  induction xs with
  | nil => simp [sizeOfMask,tally]
  | cons x xs ih =>
    have row : bill M a b (x::xs) cuts = bill M a b xs cuts +
        (if victim M a b x then mistakes x (fun S => dropBit M a b S x) cuts else 0) := by
      clear hard ih
      induction cuts with
      | nil => simp [bill,mistakes]
      | cons S ss h =>
        simp only [bill,mistakes,sizeOfMask,tally,error] at h ⊢
        grind
    rw [row]
    have := hard x
    simp only [sizeOfMask,tally,Nat.mul_add] at ih ⊢
    split <;> simp_all only [Nat.mul_one,Nat.mul_zero] <;> grind

/-- A finite multiset of complementary cuts plugs directly into the
independent-batch hypothesis of the anchor predictor. -/
theorem cap (xs : List α) (ord : SwapComponents.order p xs)
    (nd : xs.Nodup) (full : ∀ z, z ∈ xs)
    (cuts : List (Mask α)) (r : Mask α → Nat)
    (budget : ∀ S ∈ cuts, span M p xs S (r S))
    (k D : Nat) (pos : 0 < k) (small : 2*(cuts.map r).sum ≤ k*D)
    (hard : ∀ x, ∀ f : Mask α → Prop,
      (∀ S T, (∀ y, SwapComponents.edge M p x y → S y → T y) → f S → f T) →
      k ≤ mistakes x f cuts) :
    WitnessAnchors.cap M p xs D := by
  intro a b early all
  have start : Ext p (earlier a) := by
    have e : mix a b (fun _ => False) = a := by funext x; simp [mix]
    rw [← e]; exact all _
  have ok : ∀ S, Ext p (earlier (slot M a b S)) := fun S => all _
  rw [← volume early start (ok allItems) xs nd full]
  have ub : bill M a b xs cuts ≤ 2*(cuts.map r).sum := by
    clear hard small
    induction cuts with
    | nil => simp [bill]
    | cons S ss ih =>
      have h := cost early start ok xs nd full S (r S) (budget S (by simp))
      have t := ih (fun T m => budget T (List.mem_cons_of_mem _ m))
      simp only [bill,List.map_cons,List.sum_cons]
      omega
  have lb := charge (M := M) (a := a) (b := b) xs cuts k (fun x _ =>
    hard x _ (fun _ _ sub => neighbour early ok xs ord full x (fun y e _ => sub y e)))
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans lb (Nat.le_trans ub small)) pos

end
end LinearMatroid.CutDecoding
