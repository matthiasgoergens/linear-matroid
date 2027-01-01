import LinearMatroid.DirectExchange
import LinearMatroid.ChainProbe

/-! Maximise all prefixes of a chain subject to prescribed losses. -/
namespace LinearMatroid.ChainLosers
open InversionMatch ExchangeCover SwapComponents
variable {α : Type} {M : Rank α} {R : α → α → Prop} {C L W : Mask α}
  {p q : Order α}

def legal (M : Rank α) (R : α → α → Prop) (L : Mask α) (p : Order α) :=
  respects R p ∧ ∀ x, L x → ¬ win M p x

/-- Keep p's prefix. Insert the missing part of q's prefix in q order.
Then resume p, skipping inserted labels. -/
def splice (p q : Order α) (c : α) : Order α where
  size := p.size + q.size + p.size
  pos x := if p.pos x < p.pos c then p.pos x else
    if q.pos x < q.pos c then p.size + q.pos x else p.size + q.size + p.pos x
  bound x := by have := p.bound x; have := q.bound x; split <;> first | omega | split <;> omega
  inj := by
    intro x y h
    have := p.bound x
    have := p.bound y
    have := q.bound x
    have := q.bound y
    by_cases a : p.pos x = p.pos y
    · exact p.inj a
    by_cases b : q.pos x = q.pos y
    · exact q.inj b
    split at h <;> split at h <;> try split at h <;> try split at h
    all_goals omega

theorem retain (c x y : α) (h : p.pos x < p.pos y)
    (stay : p.pos y < p.pos c ∨ q.pos c ≤ q.pos y) :
    (splice p q c).pos x < (splice p q c).pos y := by
  have := p.bound x
  have := q.bound x
  simp only [splice]
  split <;> split <;> try split <;> try split
  all_goals omega

theorem insert (c x y : α) (h : q.pos x < q.pos y)
    (new : p.pos c ≤ p.pos y) (pre : q.pos y ≤ q.pos c) :
    (splice p q c).pos x < (splice p q c).pos y := by
  have := p.bound x
  have := q.bound x
  simp only [splice]
  split <;> split <;> try split <;> try split
  all_goals omega

theorem spliceLegal (hp : legal M R L p) (hq : legal M R L q) (c : α) :
    legal M R L (splice p q c) := by
  have sub (y : α) :
      (∀ x, p.pos x < p.pos y → (splice p q c).pos x < (splice p q c).pos y) ∨
      (∀ x, q.pos x < q.pos y → (splice p q c).pos x < (splice p q c).pos y) := by
    by_cases a : p.pos y < p.pos c ∨ q.pos c ≤ q.pos y
    · exact Or.inl fun x h => retain c x y h a
    · exact Or.inr fun x h => insert c x y h (by omega) (by omega)
  constructor
  · intro x y e
    exact (sub y).elim (fun t => t x (hp.1 _ _ e)) (fun t => t x (hq.1 _ _ e))
  · intro y l w
    rcases sub y with h | h
    · exact hp.2 y l (Rank.smaller h w)
    · exact hq.2 y l (Rank.smaller h w)

def chain (R : α → α → Prop) (C : Mask α) :=
  ∀ c d, C c → C d → c = d ∨ R c d ∨ R d c

theorem maximise (ch : chain R C) (hp : legal M R L p) (pairs : List (α × α)) :
    ∃ t, legal M R L t ∧ ∀ z ∈ pairs, C z.2 → ∀ q, legal M R L q →
      q.pos z.1 < q.pos z.2 → t.pos z.1 < t.pos z.2 := by
  induction pairs with
  | nil => exact ⟨p,hp,by simp⟩
  | cons z zs ih =>
    obtain ⟨t,ht,H⟩ := ih
    by_cases a : C z.2 ∧ ∃ q, legal M R L q ∧ q.pos z.1 < q.pos z.2
    · obtain ⟨cc,q,hq,h⟩ := a
      refine ⟨splice t q z.2,spliceLegal ht hq _,?_⟩
      intro u hu cu r hr e
      rcases List.mem_cons.mp hu with rfl | mem
      · exact insert _ _ _ h (Nat.le_refl _) (Nat.le_refl _)
      · apply retain _ _ _ (H u mem cu r hr e)
        rcases ch _ _ cc cu with eq | f | f
        · exact Or.inr (Nat.le_of_eq (congrArg q.pos eq))
        · exact Or.inr (Nat.le_of_lt (hq.1 _ _ f))
        · exact Or.inl (ht.1 _ _ f)
    · refine ⟨t,ht,?_⟩
      intro u hu cu r hr e
      rcases List.mem_cons.mp hu with rfl | mem
      · exact False.elim (a ⟨cu,r,hr,e⟩)
      · exact H u mem cu r hr e

/-- A record charges only rows whose forecast cut is still unresolved.
The early p and late t agree on all probes. The record q need not. -/
theorem charge {t : Order α}
    (hp : respects R p) (ht : respects R t) (hq : respects R q)
    (cover : ∀ y x, C y → edge M R y x → W x)
    (kept : ∀ x, W x → ¬ win M t x → ¬ win M q x)
    (earliest : ∀ x y, C y → t.pos x < t.pos y → q.pos x < q.pos y)
    (ys bad : List α) (nd : ys.Nodup)
    (miss : ∀ y ∈ ys, C y ∧ win M t y ∧ ¬ win M p y)
    (hit : ∀ x y, C y → edge M R x y → p.pos x < p.pos y →
      q.pos y < q.pos x → t.pos y < t.pos x → x ∈ bad) :
    ys.length ≤ bad.length := by
  have survives (y : α) (hy : y ∈ ys) : win M q y ∧ ¬ win M p y := by
    obtain ⟨cy,yes,no⟩ := miss y hy
    refine ⟨?_,no⟩
    apply Classical.byContradiction
    intro lost
    obtain ⟨x,w,l,e,_⟩ := DirectExchange.opposite ht hq yes lost
    exact kept x (cover y x cy e) l w
  obtain ⟨ps,eq,dist,good⟩ := ExchangeCover.matching hp hq ys nd survives
  have sub : ps.map Prod.fst ⊆ bad := by
    intro x hx
    obtain ⟨⟨a,y⟩,mem,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,_,e,u,v⟩ := good _ mem
    have cy := (miss y (by rw [← eq]; exact List.mem_map_of_mem mem)).1
    apply hit a y cy e u v
    have ne : t.pos a ≠ t.pos y := fun h => e.1 (t.inj h)
    have neg : ¬ t.pos a < t.pos y := fun h => Nat.lt_asymm v (earliest _ _ cy h)
    omega
  have len := List.Nodup.length_le_of_subset dist sub
  rw [← eq,List.length_map]
  simpa using len

theorem bound {β : Type} [DecidableEq β] {a : β} {xs zs : List β} {b m d k : Nat}
    (tr : ChainProbe.Trace b a xs m d zs) (mem : a ∈ xs)
    (menu : xs.length ≤ 2^m) (paid : k ≤ d) : b*k ≤ 2*m := by
  have := ChainProbe.errors tr mem menu
  have := Nat.mul_le_mul_left b paid
  omega

end LinearMatroid.ChainLosers
