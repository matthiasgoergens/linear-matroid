import LinearMatroid.LocalRows

/-! Either endpoint can host a sorted row. Each row has two signs. -/
namespace LinearMatroid.OrientedRows
open InversionMatch ExchangeCover SwapComponents ChainLosers LocalRows
variable {α β : Type} {M : Rank α} {R : α → α → Prop} {L : Mask α}
  {t : Order α} {q p : α → Order α} {y x z w : α}

/-- A signed row of ordered tests. The first coordinate is the target,
the second the trigger. -/
def row (R : α → α → Prop) (E : α → α → Prop) :=
  (∀ a b c d, E a b → E c d → a = c) ∨
  (∀ a b c d, E a b → E c d → b = d ∧ (a = c ∨ R a c ∨ R c a))

def hit (M : Rank α) (q p : α → Order α) (y x : α) :=
  dot M (q y) (p y) y x ∧ (p y).pos x < (p y).pos y

/-- For a fixed record and final transcript, the prefix families are
nested on comparable targets. -/
def nested (R : α → α → Prop) (q p : α → Order α) :=
  ∀ y z, R y z → (q z).pos y < (q z).pos z ∧
    (∀ u, (q y).pos u < (q y).pos y → (q z).pos u < (q z).pos z) ∧
    ∀ x, (p y).pos x < (p y).pos y →
    ∀ u, (p y).pos u < (p y).pos x → (p z).pos u < (p z).pos x

theorem distinct (h : nested R q p) (a : hit M q p y x)
    (b : hit M q p z x) (e : R y z) : False := by
  obtain ⟨s,l,r⟩ := h y z e
  exact separate a.1 b.1 s l (r x a.2)

theorem uniqueRow {E : α → α → Prop} (r : row R E) (h : nested R q p)
    (a : hit M q p y x) (b : hit M q p z w) (u : E y x) (v : E z w) : y = z := by
  rcases r with left | right
  · exact left _ _ _ _ u v
  obtain ⟨rfl,e⟩ := right _ _ _ _ u v
  rcases e with eq | yz | zy
  · exact eq
  · exact False.elim (distinct h a b yz)
  · exact False.elim (distinct h b a zy)

/-- The strongest forecast a < b implies y < x. Hence its comparison
is unresolved whenever the trigger pair can reverse. -/
theorem reverseForecast {a b : α} {s : Order α} (hs : respects R s)
    (before : a = y ∨ R y a) (after : b = x ∨ R b x)
    (rev : s.pos x < s.pos y) : s.pos b < s.pos a := by
  unfold respects at hs
  grind

/-- Charge every uncertain winning target, allowing either endpoint
to host its row. bad lists the unresolved signed forecasts. -/
theorem charge (ht : respects R t) (hp : ∀ y, respects R (p y))
    (hq : ∀ y, legal M R L (q y)) (h : nested R q p)
    (early : ∀ y x, t.pos x < t.pos y → (q y).pos x < (q y).pos y)
    (ys : List α) (nd : ys.Nodup)
    (miss : ∀ y ∈ ys, win M t y ∧ ¬ win M (p y) y)
    (bits : ∀ y ∈ ys, ∀ x, edge M R y x → ¬ win M t x → L x)
    (E : β → α → α → Prop) (rows : ∀ i, row R (E i))
    (cover : ∀ y ∈ ys, ∀ x, edge M R y x → ∃ i, E i y x)
    (bad : List β)
    (forecast : ∀ i y x, E i y x → (q y).pos y < (q y).pos x →
      ∃ a b, t.pos a < t.pos b ∧ (a = y ∨ R y a) ∧ (b = x ∨ R b x) ∧
        ((p y).pos b < (p y).pos a → i ∈ bad)) :
    ys.length ≤ bad.length := by
  have pay (y : α) (hy : y ∈ ys) : ∃ i ∈ bad, ∃ x, hit M q p y x ∧ E i y x := by
    obtain ⟨yes,no⟩ := miss y hy
    obtain ⟨x,d,e,u,_,v⟩ := witness (W := edge M R y) ht (hp y) (hq y)
      (fun _ e => e) (bits y hy) (early y) yes no
    obtain ⟨i,ei⟩ := cover y hy x e
    obtain ⟨a,b,_,l,r,f⟩ := forecast i y x ei u
    exact ⟨i,f (reverseForecast (hp y) l r v),x,⟨d,v⟩,ei⟩
  suffices aux : ∀ zs : List α, zs.Nodup → zs ⊆ ys →
      ∃ is : List β, is.length = zs.length ∧ is.Nodup ∧ is ⊆ bad ∧
        ∀ i ∈ is, ∃ y ∈ zs, ∃ x, hit M q p y x ∧ E i y x by
    obtain ⟨is,eq,n,s,_⟩ := aux ys nd (fun _ h => h)
    rw [← eq]
    exact List.Nodup.length_le_of_subset n s
  intro zs
  induction zs with
  | nil => intros; exact ⟨[],by simp⟩
  | cons y zs ih =>
    intro n sub
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp n
    obtain ⟨is,eq,nn,s,g⟩ := ih tail (fun z hz => sub (by simp [hz]))
    obtain ⟨i,mem,x,a,u⟩ := pay y (sub (by simp))
    have hi : i ∉ is := by
      intro hi
      obtain ⟨z,hz,w,b,v⟩ := g i hi
      exact fresh ((uniqueRow (rows i) h a b u v).symm ▸ hz)
    refine ⟨i::is,by simp [eq], List.nodup_cons.mpr ⟨hi,nn⟩,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact mem
      · exact s hj
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨y,by simp,x,a,u⟩
      · obtain ⟨z,hz,hx⟩ := g j hj
        exact ⟨z,by simp [hz],hx⟩

end LinearMatroid.OrientedRows
