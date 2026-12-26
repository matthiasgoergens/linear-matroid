import LinearMatroid.DotCells

/-! Exceptional vertices and decreasing subsequences of canonical dots. -/
namespace LinearMatroid.DotLayers
open Classical InversionMatch DotCells HiddenHierarchy Freeze
variable {α : Type} {M : Rank α} {p q : Order α} {x y : α}

def gap (M : Rank α) (Z A : Mask α) := M.r (join A Z) - M.r A

def base (p q : Order α) (Z : Mask α) (x y : α) : Mask α :=
  fun t => rect p q x (q.pos y) t ∧ ¬ Z t

def layer (M : Rank α) (p q : Order α) (Z : Mask α) (x y : α) :=
  gap M Z (base p q Z x y)

def linked (M : Rank α) (p q : Order α) (Z : Mask α) (x y : α) :=
  ∀ c : Mask α, (∀ z b, ¬ Z z → ¬ Z b → fund M p z b → q.pos z < q.pos b →
    (c b ↔ c z)) → c x → c y

def broken (M : Rank α) (p q : Order α) (Z : Mask α) (x y : α) :=
  dot M p q x y ∧ ¬ Z x ∧ ¬ Z y ∧ ¬(linked M p q Z x y ∧ linked M q p Z y x)

variable (xs : List α) (full : ∀ a, a ∈ xs)
include xs full

theorem anti (Z : Mask α) {A B : Mask α} (ab : Sub A B) :
    gap M Z B ≤ gap M Z A := by
  have := dr M xs full ab Z
  unfold gap
  omega

theorem transfer (Z A U V : Mask α) (x : α)
    (au : Sub A U) (_uz : Sub U (join A Z)) (_av : Sub A V) (vz : Sub V (join A Z))
    (eq : gap M Z A = gap M Z (add x A)) :
    M.r U < M.r (add x U) → M.r V < M.r (add x V) := by
  intro inc
  apply Rank.smaller vz
  have := Rank.smaller au inc
  have := mono M xs full (A := A) (B := join A Z) (fun _ => Or.inl)
  have := mono M xs full (A := add x A) (B := join (add x A) Z) (fun _ => Or.inl)
  unfold gap at eq
  rw [show join (add x A) Z = add x (join A Z) by funext a; simp [join,add,or_assoc]] at *
  omega

theorem safe (Z : Mask α) (d : dot M p q x y) (zy : ¬ Z y)
    (eq : layer M p q Z x y = gap M Z (add x (add y (base p q Z x y)))) :
    linked M p q Z x y := by
  intro c hc cx
  let A := base p q Z x y
  let B := rect p q x (q.pos y)
  let V : Mask α := fun b => A b ∨ (Z b ∧ win M p b)
  have ab : Sub A B := fun _ h => h.1
  have av : Sub A V := fun _ => Or.inl
  have bz : Sub B (join A Z) := by
    intro b hb; by_cases h : Z b
    · exact Or.inr h
    exact Or.inl ⟨hb,h⟩
  have vz : Sub V (join A Z) := fun _ h => h.imp_right And.left
  change gap M Z A = gap M Z (add x (add y A)) at eq
  have ax := anti (M := M) xs full Z (A := A) (B := add x A) (fun _ => Or.inr)
  have xa := anti (M := M) xs full Z (A := add x A) (B := add x (add y A))
    (fun _ h => h.imp_right Or.inr)
  have ay := anti (M := M) xs full Z (A := A) (B := add y A) (fun _ => Or.inr)
  have ya := anti (M := M) xs full Z (A := add y A) (B := add x (add y A)) (fun _ => Or.inr)
  have inc := transfer (M := M) xs full Z A B V x ab bz av vz (by omega) d.1
  have no : ¬ M.r (add y V) < M.r (add x (add y V)) := by
    intro h
    have a := d.2
    unfold live at a
    rw [nextRect] at a
    apply a
    apply transfer (M := M) xs full Z (add y A) (add y V) (add y B) x
      (fun t g => g.imp_right (av t)) _ (fun t g => g.imp_right (ab t)) _ (by omega) h
    all_goals
      rw [show join (add y A) Z = add y (join A Z) by funext t; simp [add,join,or_assoc]]
    · exact fun t g => g.imp_right (vz t)
    · exact fun t g => g.imp_right (bz t)
  apply parallelCell xs full (canonical xs full M p) c V _ (source d) inc no cx
  intro z hz b hb
  change fund M p z b at hb
  by_cases vb : V b
  · exact Or.inl vb
  right
  have zb : ¬ Z b := fun t => vb (Or.inr ⟨t,hb.1⟩)
  have nb : ¬ B b := fun t => vb (Or.inl ⟨t,zb⟩)
  have zz : ¬ Z z := by
    intro zz
    rcases hz with (ha|ha)|rfl
    · exact ha.2 zz
    · have miss : z ≠ b := by intro e; exact zb (e ▸ zz)
      have f := hb.2
      rw [show add z (fun t => win M p t ∧ t ≠ b) = (fun t => win M p t ∧ t ≠ b) by
        funext t; simp only [add]; grind] at f
      omega
    exact zy zz
  have earlier := (canonical xs full M p).early z b hb
  by_cases ne : z = b
  · subst z; rfl
  have neq : q.pos z ≠ q.pos b := fun e => ne (q.inj e)
  apply hc z b zz zb hb
  have h : B z ∨ z = y := by
    rcases hz with (ha|ha)|e
    · exact Or.inl ha.1
    · exact False.elim (zz ha.1)
    exact Or.inr e
  simp only [B,rect] at h nb
  rcases h with h|rfl <;> omega

theorem drop (Z : Mask α) (h : broken M p q Z x y) :
    gap M Z (add x (add y (base p q Z x y))) < layer M p q Z x y := by
  have le := anti (M := M) xs full Z (A := base p q Z x y)
    (B := add x (add y (base p q Z x y))) (fun _ a => Or.inr (Or.inr a))
  apply Nat.lt_of_le_of_ne le
  intro eq
  apply h.2.2.2
  refine ⟨safe xs full Z h.1 h.2.2.1 eq.symm, safe xs full Z (transpose h.1) h.2.1 ?_⟩
  unfold layer
  rw [show base q p Z y x = base p q Z x y by funext t; simp [base,rect,or_comm],
      show add y (add x (base p q Z x y)) = add x (add y (base p q Z x y)) by
        funext t; simp [add,or_left_comm]]
  exact eq.symm

theorem decreasing (Z : Mask α) {u v : α} (h : broken M p q Z x y)
    (k : broken M p q Z u v) (same : layer M p q Z x y = layer M p q Z u v)
    (lt : p.pos x < p.pos u) : q.pos v < q.pos y := by
  apply Nat.lt_of_not_ge
  intro ge
  have ne : q.pos y ≠ q.pos v := by
    intro e
    obtain rfl := q.inj e
    have := unique (transpose h.1) (transpose k.1)
    subst u; omega
  have a := drop xs full Z h
  have b := anti (M := M) xs full Z (A := add x (add y (base p q Z x y)))
    (B := base p q Z u v) (by
      intro t ht
      have := h.2.1
      have := h.2.2.1
      simp only [base,rect,add] at *
      rcases ht with rfl|(rfl|ht) <;> grind)
  unfold layer at *
  omega

/-- Levels are integers in an interval of length the connectivity of Z. -/
theorem range (Z : Mask α) (h : broken M p q Z x y) :
    M.r (fun _ => True) - M.r (fun t => ¬ Z t) < layer M p q Z x y ∧
    layer M p q Z x y ≤ M.r Z := by
  have a := anti (M := M) xs full Z (A := add x (add y (base p q Z x y)))
    (B := fun t => ¬ Z t) (by
      intro t ht
      rcases ht with rfl|(rfl|ht)
      · exact h.2.1
      · exact h.2.2.1
      exact ht.2)
  have b := anti (M := M) xs full Z (A := fun _ => False) (B := base p q Z x y)
    (fun _ f => False.elim f)
  have l := drop xs full Z h
  unfold gap at a b
  rw [show join (fun t => ¬ Z t) Z = (fun _ => True) by
    funext t; simp [join,Classical.or_iff_not_imp_left]] at a
  rw [show join (fun _ => False) Z = Z by funext t; simp [join], M.zero] at b
  unfold layer gap at *
  omega

end LinearMatroid.DotLayers
