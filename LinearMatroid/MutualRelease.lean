import LinearMatroid.FreeRows

/-! A square of release sets. The equivalence uses only uniqueness of
optimisation on nested faces. The single exchange law makes the mutual
pairs a matching. -/
namespace LinearMatroid.MutualRelease
open Classical FreeRows Repair
noncomputable section
variable {α : Type}

def dropOne (i : α) (S : Mask α) : Mask α := fun y => y ≠ i ∧ S y

def bottom (F : Mask α → Mask α) (S : Mask α) (b x : α) :=
  ¬ S b ∧ ¬ S x ∧ F (add b S) = F S ∧ F (add x S) = F S ∧
    F (add b (add x S)) ≠ F S

def top (F : Mask α → Mask α) (T : Mask α) (b x : α) :=
  T b ∧ T x ∧ F (dropOne b T) = F (dropOne x T) ∧ F (dropOne b T) ≠ F T

/-- A common optimum on the two intermediate faces is feasible on
their intersection. Optimality is expressed by persistence on fixing
a label that already agrees with the reference. -/
theorem square (F : Mask α → Mask α) (B S : Mask α) (b x : α)
    (ne : b ≠ x) (hb : ¬ S b) (hx : ¬ S x)
    (fixed : ∀ T i, ¬ T i → (F T i ↔ B i))
    (persist : ∀ T i, (F (add i T) i ↔ B i) → F (add i T) = F T) :
    bottom F S b x ↔ top F (add b (add x S)) b x := by
  have d₁ : dropOne b (add b (add x S)) = add x S := by
    funext y; simp [dropOne,add]; grind
  have d₂ : dropOne x (add b (add x S)) = add b S := by
    funext y; simp [dropOne,add]; grind
  unfold top bottom
  rw [d₁,d₂]
  constructor
  · rintro ⟨_,_,u,v,w⟩
    exact ⟨Or.inl rfl,Or.inr (Or.inl rfl),v.trans u.symm,fun e => w (e.symm.trans v)⟩
  · rintro ⟨_,_,e,w⟩
    have h := fixed (add b S) x (by simp [add,Ne.symm ne,hx])
    have v := persist S x (by rw [e]; exact h)
    exact ⟨hb,hx,e.symm.trans v,v,fun a => w (v.trans a.symm)⟩

theorem matching (F : Mask α → Mask α) (T : Mask α) (b x y : α)
    (one : ∀ u v, F T u → ¬ F (dropOne b T) u →
      F T v → ¬ F (dropOne b T) v → u = v)
    (hx : top F T b x) (hy : top F T b y)
    (win : F T x) (win' : F T y)
    (out : ¬ F (dropOne x T) x) (out' : ¬ F (dropOne y T) y) : x = y :=
  one x y win (by rw [hx.2.2.1]; exact out) win' (by rw [hy.2.2.1]; exact out')

/-- Condition on every coin except the row b and outsider x. The four
relative masses are cd, d, c and 1. -/
def four (c d : Nat) (S : Mask α) (b x : α) (P : Mask α → Prop) :=
  c*d*bit (P S) + d*bit (P (add b S)) + c*bit (P (add x S)) +
    bit (P (add b (add x S)))

theorem identity (F : Mask α → Mask α) (B S : Mask α) (b x : α)
    (ne : b ≠ x) (hb : ¬ S b) (hx : ¬ S x)
    (fixed : ∀ T i, ¬ T i → (F T i ↔ B i))
    (persist : ∀ T i, (F (add i T) i ↔ B i) → F (add i T) = F T)
    (c d : Nat) :
    four c d S b x (fun U => bottom F U b x) =
    c*d*four c d S b x (fun U => top F U b x) := by
  have eq := square F B S b x ne hb hx fixed persist
  have z₁ : ¬ bottom F (add b S) b x := fun h => h.1 (.inl rfl)
  have z₂ : ¬ bottom F (add x S) b x := fun h => h.2.1 (.inl rfl)
  have z₃ : ¬ bottom F (add b (add x S)) b x := fun h => h.1 (.inl rfl)
  have z₄ : ¬ top F S b x := fun h => hb h.1
  have z₅ : ¬ top F (add b S) b x := fun h => hx (h.2.1.resolve_left (Ne.symm ne))
  have z₆ : ¬ top F (add x S) b x := fun h => hb (h.1.resolve_left ne)
  simp [four,bit,z₁,z₂,z₃,z₄,z₅,z₆,eq]

/-- Charge every false reference winner to a sampled change, a
sensitive endpoint or a residual edge. Counts may be scaled. -/
theorem distance (D k u v l m c d : Nat)
    (cover : D ≤ k+u+v+l) (rows : u = c*k) (cols : v = d*k)
    (edges : l = c*d*m) : D ≤ (1+c+d)*k + c*d*m := by
  simp only [Nat.add_mul,Nat.one_mul]
  omega

end
end LinearMatroid.MutualRelease
