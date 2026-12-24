import Std

/-! Columns are indexed by their true order in the proof. No such
order is needed to choose the defaults. m denotes no nomination. -/
namespace LinearMatroid.TableRounds
open Classical
noncomputable section
variable {α β : Type}

def fibre (v : α → Nat → β) (A : α → Prop) (j : Nat) (b : β) :=
  fun x => A x ∧ v x j = b

def deep (v : α → Nat → β) (m : Nat) : Nat → (α → Prop) → Prop
  | 0, A => ∃ x, A x
  | d+1, A => ∃ j < m, ∃ b c, b ≠ c ∧
      deep v m d (fibre v A j b) ∧ deep v m d (fibre v A j c)

theorem subset (v : α → Nat → β) (m d : Nat) (A B : α → Prop)
    (inc : ∀ x, A x → B x) (h : deep v m d A) : deep v m d B := by
  induction d generalizing A B with
  | zero =>
    obtain ⟨x,hx⟩ := h
    exact ⟨x,inc x hx⟩
  | succ d ih =>
    obtain ⟨j,hj,b,c,ne,l,r⟩ := h
    exact ⟨j,hj,b,c,ne,ih _ _ (fun x p => ⟨inc x p.1,p.2⟩) l,
      ih _ _ (fun x p => ⟨inc x p.1,p.2⟩) r⟩

theorem defaultExists (v : α → Nat → β) (m d : Nat) (A : α → Prop)
    (nonempty : ∃ x, A x) (h : ¬ deep v m (d+1) A) (j : Nat) (hj : j < m) :
    ∃ b, ∀ c, c ≠ b → ¬ deep v m d (fibre v A j c) := by
  by_cases e : ∃ b, deep v m d (fibre v A j b)
  · obtain ⟨b,hb⟩ := e
    exact ⟨b, fun c ne hc => h ⟨j,hj,c,b,ne,hc,hb⟩⟩
  · obtain ⟨x,_⟩ := nonempty
    exact ⟨v x j,fun c _ hc => e ⟨c,hc⟩⟩

def first (v : α → Nat → β) (x y : α) (j : Nat) :=
  v x j ≠ v y j ∧ ∀ i < j, v x i = v y i

def valid (v : α → Nat → β) (m : Nat) (A : α → Prop) (base : Nat → β)
    (n : α → Nat) := ∀ x, A x → n x ≤ m ∧
      (∀ i < n x, v x i = base i) ∧ (n x < m → v x (n x) ≠ base (n x))

def splits (v : α → Nat → β) (A : α → Prop) (j : Nat) :=
  ∃ x y, A x ∧ A y ∧ first v x y j

def child (v : α → Nat → β) (A : α → Prop) (n : α → Nat) (i : Nat) (b : β) :=
  fun x => A x ∧ n x = i ∧ v x i = b

theorem progress (v : α → Nat → β) (m d : Nat) (A : α → Prop)
    (base : Nat → β) (n : α → Nat) (ok : valid v m A base n)
    (good : ∀ j < m, ∀ c, c ≠ base j → ¬ deep v m d (fibre v A j c))
    (i : Nat) (hi : i < m) (b : β) : ¬ deep v m d (child v A n i b) := by
  intro h
  have e : ∃ x, child v A n i b x := by
    cases d with
    | zero => exact h
    | succ d =>
      have aux (k : Nat) (S : α → Prop) (p : deep v m k S) : ∃ x, S x := by
        induction k generalizing S with
        | zero => exact p
        | succ k ih =>
          obtain ⟨_,_,_,_,_,l,_⟩ := p
          obtain ⟨x,m⟩ := ih _ l
          exact ⟨x,m.1⟩
      exact aux _ _ h
  obtain ⟨x,hx,eq,hb⟩ := e
  have ne := (ok x hx).2.2 (by omega)
  rw [eq,hb] at ne
  exact good i hi b ne (subset v m d _ _ (fun _ r => ⟨r.1,r.2.2⟩) h)

theorem decompose (v : α → Nat → β) (m : Nat) (A : α → Prop)
    (base : Nat → β) (n : α → Nat) (ok : valid v m A base n) (j : Nat) (hj : j < m) :
    splits v A j ↔
      (∃ x y, A x ∧ A y ∧ n x = j ∧ j < n y) ∨
      (∃ x y, A x ∧ A y ∧ n x = j ∧ n y = j ∧ v x j ≠ v y j) ∨
      (∃ i < j, ∃ b, splits v (child v A n i b) j) := by
  constructor
  · rintro ⟨x,y,hx,hy,ne,agree⟩
    obtain ⟨_,px,_⟩ := ok x hx
    obtain ⟨_,py,_⟩ := ok y hy
    by_cases a : n x < j
    · have b : n y = n x := by
        by_cases lt : n y < n x
        · have f := (ok y hy).2.2 (by omega)
          exact False.elim (f ((agree _ (by omega)).symm.trans (px _ lt)))
        by_cases gt : n x < n y
        · have f := (ok x hx).2.2 (by omega)
          exact False.elim (f ((agree _ a).trans (py _ gt)))
        omega
      exact .inr (.inr ⟨n x,a,v y (n x),x,y,⟨hx,rfl,agree _ a⟩,⟨hy,b,rfl⟩,ne,agree⟩)
    have b : j ≤ n y := by
      apply Nat.le_of_not_lt
      intro lt
      exact (ok y hy).2.2 (by omega) ((agree _ lt).symm.trans (px _ (by omega)))
    by_cases e : n x = j
    · by_cases f : n y = j
      · exact .inr (.inl ⟨x,y,hx,hy,e,f,ne⟩)
      · exact .inl ⟨x,y,hx,hy,e,by omega⟩
    · have f : n y = j := by
        by_cases lt : j < n y
        · exact False.elim (ne ((px _ (by omega)).trans (py _ lt).symm))
        omega
      exact .inl ⟨y,x,hy,hx,f,by omega⟩
  · rintro (⟨x,y,hx,hy,e,lt⟩ | ⟨x,y,hx,hy,e,f,ne⟩ | ⟨i,_,b,x,y,hx,hy,p⟩)
    · have a := (ok x hx).2.2 (by omega)
      rw [e] at a
      exact ⟨x,y,hx,hy,fun eq => a (eq.trans ((ok y hy).2.1 j lt)),
        fun i p => ((ok x hx).2.1 i (by omega)).trans ((ok y hy).2.1 i (by omega)).symm⟩
    · exact ⟨x,y,hx,hy,ne,
        fun i p => ((ok x hx).2.1 i (by omega)).trans ((ok y hy).2.1 i (by omega)).symm⟩
    · exact ⟨x,y,hx.1,hy.1,p⟩

end
end LinearMatroid.TableRounds
