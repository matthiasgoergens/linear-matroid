import LinearMatroid.Cover

/-! Answer-only extremum queries. W is placed first, Z last.
The middle is unconstrained. -/
namespace LinearMatroid.FilterHits
open Classical
noncomputable section
variable {α : Type}

def hit (family : Mask α → Prop) (W : Mask α) :=
  ∀ S, family S → ∃ x, W x ∧ S x

def reduced (family : Mask α → Prop) (W : Mask α) :=
  hit family W ∧ ∀ V, Sub V W → hit family V → Sub W V

def reported (family : Mask α → Prop) (before : α → α → Prop) (x : α) :=
  ∃ S, family S ∧ S x ∧ ∀ y, S y → ¬before y x

theorem privateEdge {family : Mask α → Prop} {W : Mask α}
    (minim : reduced family W) {x : α} (hx : W x) :
    ∃ S, family S ∧ S x ∧ ∀ y, S y → W y → y = x := by
  have h : ¬hit family (fun y => W y ∧ y ≠ x) :=
    fun m => (minim.2 _ (fun _ u => u.1) m x hx).2 rfl
  unfold hit at h
  simp only [not_forall,not_exists] at h
  obtain ⟨S,hS⟩ := h
  have f : family S := by grind
  obtain ⟨y,hy,m⟩ := minim.1 S f
  exact ⟨S,f,by grind,by grind⟩

theorem realise {family : Mask α → Prop} {W : Mask α} {before : α → α → Prop}
    (minim : reduced family W) (irr : ∀ x, ¬before x x)
    (first : ∀ x y, W x → ¬W y → before x y)
    (closed : ∀ x y, W x → before y x → W y) :
    ∀ x, reported family before x ↔ W x := by
  intro x
  constructor
  · rintro ⟨S,f,hx,m⟩
    obtain ⟨y,hy,t⟩ := minim.1 S f
    exact Classical.byContradiction (fun h => m y t (first y x hy h))
  · intro hx
    obtain ⟨S,f,m,u⟩ := privateEdge minim hx
    refine ⟨S,f,m,?_⟩
    intro y sy b
    have := u y sy (closed x y hx b)
    subst y
    exact irr x b

/-- At a basis row the queried minimum is either the row itself
or an adjacent outsider. At an outsider use the dual rule. -/
def touches (edge : α → α → Prop) (T : Mask α) (x : α) :=
  ∃ y, edge x y ∧ T y

def valid (edge : α → α → Prop) (good bad : Mask α) :=
  (∀ x, good x → ¬bad x) ∧ ∀ x, good x ∨ touches edge bad x

def core (edge : α → α → Prop) (T : Mask α) := ∀ x, T x → touches edge T x
def live (edge : α → α → Prop) (T : Mask α) :=
  fun x => touches edge T x ∧ ¬T x

theorem extract {edge : α → α → Prop} {good bad : Mask α} (h : valid edge good bad) :
    core edge bad ∧ Sub (fun x => ¬good x ∧ ¬bad x) (live edge bad) :=
  ⟨fun x b => (h.2 x).resolve_left (fun g => h.1 x g b),
   fun x u => ⟨(h.2 x).resolve_left u.1,u.2⟩⟩

theorem build {edge : α → α → Prop} {T : Mask α} (h : core edge T) :
    valid edge (fun x => ¬touches edge T x) T ∧
    ∀ x, (¬(¬touches edge T x) ∧ ¬T x) ↔ live edge T x :=
  ⟨⟨fun x n t => n (h x t),fun x => Classical.or_iff_not_imp_left.mpr (by simp)⟩,
    by simp [live]⟩

end
end LinearMatroid.FilterHits
