import LinearMatroid.QuarterReplay

/-! Merge two integral bases by comparisons, dominating both on every prefix. -/
namespace LinearMatroid.PriceMerge
open Classical QuarterReplay DirectedRounding
noncomputable section
variable {α : Type}

def move (c : α → Int) (x y : α) (i : α) :=
  c i + (if i = x then 1 else 0) - (if i = y then 1 else 0)

private theorem delta (xs : List α) (nd : xs.Nodup) (c : α → Int)
    (x y : α) (U : Mask α) :
    mass xs (move c x y) U = mass xs c U +
      (if x ∈ xs ∧ U x then 1 else 0) - (if y ∈ xs ∧ U y then 1 else 0) := by
  induction xs with
  | nil => simp [mass]
  | cons i xs ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
    specialize ih rest
    unfold mass at *
    simp only [List.map_cons,List.sum_cons,List.mem_cons]
    rw [ih]
    unfold move
    grind

def Prefix (w : α → Nat) (U : Mask α) :=
  ∀ i j, w i ≤ w j → U j → U i

variable (M : Caps α)

def Beats (w : α → Nat) (d c : α → Int) :=
  ∀ U, Prefix w U → mass M.xs c U ≤ mass M.xs d U

theorem step (nd : M.xs.Nodup) {c : α → Int} (hc : M.base c)
    {x y : α} (ok : M.permits c y x) :
    M.base (move c x y) ∧ ∀ w : α → Nat, w x ≤ w y → Beats M w (move c x y) c := by
  have eq (U : Mask α) := delta M.xs nd c x y U
  simp only [M.full, true_and] at eq
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro U
    rw [eq]
    have := hc.1 U
    have h := ok U
    unfold Caps.tight at h
    grind
  · unfold Caps.tight
    rw [eq]
    simpa [Caps.tight] using hc.2.1
  · unfold Caps.tight
    rw [eq]
    simpa [Caps.tight] using hc.2.2
  · intro w le U p
    rw [eq]
    have := p x y le
    grind

def dist (xs : List α) (c g : α → Int) :=
  (xs.map fun i => (g i - c i).toNat).sum

private theorem cost (xs : List α) (nd : xs.Nodup) (c g : α → Int)
    (x y : α) (up : c x < g x) (dn : g y < c y) :
    dist xs (move c x y) g + (if x ∈ xs then 1 else 0) = dist xs c g ∧
    dist xs c (move g y x) + (if x ∈ xs then 1 else 0) = dist xs c g := by
  induction xs with
  | nil => simp [dist]
  | cons i xs ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
    specialize ih rest
    unfold dist at *
    simp only [List.map_cons,List.sum_cons,List.mem_cons]
    by_cases h : i = x
    · subst i
      have ne : x ≠ y := by grind
      simp [out,move,ne] at ih ⊢
      omega
    · by_cases k : i = y
      · subst i
        simp [Ne.symm h,h,move] at ih ⊢
        omega
      · simp [h,k,Ne.symm h,move] at ih ⊢
        omega

theorem merge (nd : M.xs.Nodup) (c g : α → Int) (hc : M.base c) (hg : M.base g) :
    ∃ t : Tree α (α → Int), t.depth ≤ dist M.xs c g ∧
      ∀ w, M.base (t.eval w) ∧ Beats M w (t.eval w) c ∧ Beats M w (t.eval w) g := by
  by_cases h : ∃ x, c x < g x
  · obtain ⟨x,hx⟩ := h
    obtain ⟨y,hy,px,py⟩ := M.partner hc hg x hx
    obtain ⟨a,ga⟩ := step M nd hc px
    obtain ⟨b,gb⟩ := step M nd hg py
    have d := cost M.xs nd c g x y hx hy
    simp only [M.full, ite_true] at d
    obtain ⟨l,dl,hl⟩ := merge nd (move c x y) g a hg
    obtain ⟨r,dr,hr⟩ := merge nd c (move g y x) hc b
    refine ⟨.ask x y r l,by simp only [Tree.depth]; omega,?_⟩
    intro w
    simp only [Tree.eval]
    split
    · rename_i lt
      obtain ⟨base,p,q⟩ := hr w
      exact ⟨base,p,fun U u => Int.le_trans (gb w (by omega) U u) (q U u)⟩
    · obtain ⟨base,p,q⟩ := hl w
      exact ⟨base,fun U u => Int.le_trans (ga w (by omega) U u) (p U u),q⟩
  · have eq : c = g := by
      funext i
      by_cases lt : g i < c i
      · obtain ⟨j,hj,_⟩ := M.partner hg hc i lt
        exact (h ⟨j,hj⟩).elim
      · have : ¬ c i < g i := fun u => h ⟨i,u⟩
        omega
    subst g
    exact ⟨.leaf c,Nat.zero_le _,fun _ =>
      ⟨hc,fun _ _ => Int.le_refl _,fun _ _ => Int.le_refl _⟩⟩
termination_by dist M.xs c g
decreasing_by all_goals { have hh := cost M.xs nd c g x y hx hy; simp only [M.full, ite_true] at hh; omega }

end
end LinearMatroid.PriceMerge

namespace LinearMatroid.PriceMerge
open QuarterReplay
variable {α : Type}

/-- A hidden threshold may use a different witness leaf in every run. -/
inductive Merged (M : Caps α) (w : α → Nat) :
    List (α → Int) → (α → Int) → Nat → Prop where
  | single (b) (h : M.base b) : Merged M w [b] b 0
  | combine {xs ys a b i j c}
      (left : Merged M w xs a i) (right : Merged M w ys b j)
      (ok : M.base c) (l : Beats M w c a) (r : Beats M w c b) :
      Merged M w (xs ++ ys) c (i + j + dist M.xs a b)

theorem envelope {M : Caps α} {w : α → Nat} {xs c n}
    (run : Merged M w xs c n) :
    M.base c ∧ ∀ b ∈ xs, Beats M w c b := by
  induction run with
  | single b h =>
    refine ⟨h,?_⟩
    intro a ha
    simp only [List.mem_singleton] at ha
    subst a
    exact fun _ _ => Int.le_refl _
  | combine _ _ ok l r ih jh =>
    refine ⟨ok,?_⟩
    intro d hd U p
    rcases List.mem_append.mp hd with h | h
    · exact Int.le_trans (ih.2 d h U p) (l U p)
    · exact Int.le_trans (jh.2 d h U p) (r U p)

/-- A good cut at position i helps the label at i even if the repair
test uses the cut immediately before that label. -/
theorem retire (before after k : Nat) (adj : before ≤ after + 1)
    (hit : after ≤ k) (survives : k+1 < before ∨ k+1 < after) : False := by
  omega

end LinearMatroid.PriceMerge

namespace LinearMatroid.PriceMerge

/-- Local rank losses in disjoint summands cannot cancel. The first
two hypotheses are respectively additivity and subadditivity. -/
theorem blockLoss {α : Type} (blocks : List α) (r s : α → Nat)
    (a b : Nat) (sum : a = (blocks.map r).sum)
    (sub : b ≤ (blocks.map s).sum) (le : ∀ i ∈ blocks, s i ≤ r i) :
    (blocks.map fun i => if s i < r i then 1 else 0).sum ≤ a - b := by
  suffices h : (blocks.map fun i => if s i < r i then 1 else 0).sum +
      (blocks.map s).sum ≤ (blocks.map r).sum by omega
  clear sum sub
  induction blocks with
  | nil => simp
  | cons i xs ih =>
    specialize ih (fun j hj => le j (by simp [hj]))
    have := le i (by simp)
    simp only [List.map_cons,List.sum_cons]
    split <;> omega

end LinearMatroid.PriceMerge
