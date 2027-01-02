import Std

/-! Columns in hidden priority order. A prefix distinguishes at most
one new class at each step. Repetitions within pairs are allowed. -/
namespace LinearMatroid.PairRoute
variable {α : Type} (v : α → Nat → Bool)

def same (j : Nat) (a b : α) := ∀ i < j, v a i = v b i
def split (j : Nat) (a b : α) := same v j a b ∧ v a j ≠ v b j
def single := ∀ j a b c d, split v j a b → split v j c d → same v j a c

def bit (a b : α) (j : Nat) := v a j ^^ v b j

theorem next (a b : α) (j : Nat) :
    same v (j+1) a b ↔ same v j a b ∧ v a j = v b j := by
  unfold same
  grind

theorem flip (a b c d : Bool) (h : (a ^^ b) = (c ^^ d)) :
    (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- Equal pair sums have the same unordered prefix classes,
except that any two collapsed pairs agree. -/
theorem rigid (one : single v) (a b c d : α) (j : Nat)
    (matchBits : ∀ i < j, bit v a b i = bit v c d i) :
    (same v j a b ∧ same v j c d) ∨
    (same v j a c ∧ same v j b d) ∨
    (same v j a d ∧ same v j b c) := by
  induction j with
  | zero => simp [same]
  | succ j ih =>
    specialize ih (fun i h => matchBits i (by omega))
    have h := matchBits j (by omega)
    unfold bit at h
    have alt := flip _ _ _ _ h
    have prop (x y z t : α) (xy : same v j x y) (zt : same v j z t)
        (ne : v x j ≠ v y j) (nt : v z j ≠ v t j) :
        same v j x z := one j x y z t ⟨xy,ne⟩ ⟨zt,nt⟩
    simp only [next]
    have join (x y z t : α) (xy : same v j x y) (zt : same v j z t)
        (xz : same v j x z) : same v j y t ∧ same v j x t ∧ same v j y z := by
      unfold same at *
      grind
    rcases ih with ⟨u,w⟩|⟨u,w⟩|⟨u,w⟩
    · by_cases eq : v a j = v b j
      · grind
      have e := prop _ _ _ _ u w eq (by grind)
      have := join _ _ _ _ u w e
      grind
    · by_cases eq : v a j = v c j
      · grind
      have e := prop _ _ _ _ u w eq (by grind)
      have := join _ _ _ _ u w e
      grind
    · by_cases eq : v a j = v d j
      · grind
      have e := prop _ _ _ _ u w eq (by grind)
      have := join _ _ _ _ u w e
      grind

theorem stable (one : single v) {j : Nat} {u w a b : α}
    (cut : split v j u w) (agree : same v j a b)
    (ha : ¬same v (j+1) u a) (hb : ¬same v (j+1) u b) :
    v a j = v b j := by
  rw [next] at ha hb
  apply Classical.byContradiction
  intro ne
  have p := one j u w a b cut ⟨agree,ne⟩
  have q : same v j u b := fun i hi => (p i hi).trans (agree i hi)
  have left : v u j ≠ v a j := fun h => ha ⟨p,h⟩
  have right : v u j ≠ v b j := fun h => hb ⟨q,h⟩
  cases hu : v u j <;> cases h1 : v a j <;> cases h2 : v b j <;> simp_all

/-- A strict improvement over sample rows a,b must use the missing
child of u, even if a and b agree on the whole earlier prefix. -/
theorem missing (one : single v) {j : Nat} {u w a b c d : α}
    (cut : split v j u w) (ha : ¬same v (j+1) u a) (hb : ¬same v (j+1) u b)
    (prior : ∀ i < j, bit v a b i = bit v c d i)
    (change : bit v a b j ≠ bit v c d j) :
    same v (j+1) u c ∨ same v (j+1) u d := by
  by_cases hc : same v (j+1) u c
  · exact .inl hc
  by_cases hd : same v (j+1) u d
  · exact .inr hd
  exfalso
  apply change
  unfold bit
  rcases rigid v one a b c d j prior with ⟨s,t⟩|⟨s,t⟩|⟨s,t⟩
  · rw [stable v one cut s ha hb,stable v one cut t hc hd]
    simp
  · rw [stable v one cut s ha hc,stable v one cut t hb hd]
  · rw [stable v one cut s ha hd,stable v one cut t hb hc,Bool.xor_comm]

/-- If the anchors coincide in the prefix, or one is in the
splitting class, a pair that toggles just the next bit exists. -/
theorem improve {j : Nat} {u w a b : α} (cut : split v j u w)
    (hit : same v j a b ∨ same v j a u ∨ same v j b u) :
    ∃ c d, (∀ i < j, bit v a b i = bit v c d i) ∧ bit v a b j ≠ bit v c d j := by
  have change (x : α) (h : same v j x u) :
      ∃ z, same v j x z ∧ v x j ≠ v z j := by
    by_cases e : v x j = v u j
    · exact ⟨w, fun i l => (h i l).trans (cut.1 i l), e ▸ cut.2⟩
    · exact ⟨u,h,e⟩
  rcases hit with h|h|h
  · by_cases e : v a j = v b j
    · refine ⟨u,w,fun i l => ?_,?_⟩
      · simp [bit,h i l,cut.1 i l]
      · simp [bit,e,cut.2]
    · exact ⟨a,a,fun i l => by simp [bit,h i l],by simp [bit,e]⟩
  · obtain ⟨z,t,ne⟩ := change a h
    exact ⟨z,b,fun i l => by rw [bit,bit,t i l],by simp [bit,ne]⟩
  · obtain ⟨z,t,ne⟩ := change b h
    exact ⟨a,z,fun i l => by rw [bit,bit,t i l],by simp [bit,ne]⟩
end LinearMatroid.PairRoute
