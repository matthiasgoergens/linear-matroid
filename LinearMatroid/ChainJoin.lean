import Std

/-! Joining certified chains across a cut with few hidden switches. -/
namespace LinearMatroid.ChainJoin
variable {α : Type}

def Chain (P : α → α → Prop) (s : α → Prop) (w : α → Nat) :=
  ∀ a b, s a → s b → w a ≤ w b → P a b

def Safe (w : α → Nat) (cuts : Nat → Prop) (lo hi : α → α) (x : α) :=
  ∀ c, cuts c → ¬ (w (lo x) ≤ c ∧ c < w (hi x))

theorem join (P : α → α → Prop) (w : α → Nat) (side : α → Bool)
    (s active : α → Prop) (cuts : Nat → Prop) (lo hi : α → α)
    (trans : ∀ a b c, P a b → P b c → P a c)
    (child : ∀ i, Chain P (fun a => s a ∧ side a = i) w)
    (sep : ∀ a b, s a → s b → w a ≤ w b → side a ≠ side b →
      ∃ c, cuts c ∧ w a ≤ c ∧ c < w b)
    (bounds : ∀ x, active x → w (lo x) ≤ w x ∧ w x ≤ w (hi x) ∧
      P (lo x) x ∧ P x (hi x))
    (sorted : ∀ a b, active a → active b → w (hi a) < w (lo b) → P (hi a) (lo b)) :
    Chain P (fun x => s x ∧ active x ∧ Safe w cuts lo hi x) w := by
  rintro a b ⟨sa,aa,ha⟩ ⟨sb,ab,hb⟩ le
  by_cases e : side a = side b
  · exact child _ a b ⟨sa,e⟩ ⟨sb,rfl⟩ le
  obtain ⟨c,hc,l,r⟩ := sep a b sa sb le e
  have u := ha c hc
  have v := hb c hc
  obtain ⟨l₁,_,_,p⟩ := bounds a aa
  obtain ⟨_,r₂,q,_⟩ := bounds b ab
  exact trans _ _ _ p (trans _ _ _ (sorted a b aa ab (by omega)) q)

def bill (c : Nat) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (l,r,k)::xs => (if l ≤ c ∧ c < r then k else 0) + bill c xs

theorem single (c t : Nat) (packs : List (Nat × Nat × Nat))
    (order : packs.Pairwise (fun x y => x.2.1 ≤ y.1))
    (size : ∀ x ∈ packs, x.2.2 ≤ t) : bill c packs ≤ t := by
  have zero : ∀ xs : List (Nat × Nat × Nat), (∀ x ∈ xs, c < x.1) → bill c xs = 0 := by
    intro xs
    induction xs with
    | nil => simp [bill]
    | cons x xs ih =>
      obtain ⟨l,r,k⟩ := x
      simp only [List.mem_cons,forall_eq_or_imp]
      intro h
      simp [bill,Nat.not_le.mpr h.1,ih h.2]
  induction packs with
  | nil => simp [bill]
  | cons x xs ih =>
    obtain ⟨l,r,k⟩ := x
    rw [List.pairwise_cons] at order
    rw [bill]
    split
    · rename_i h
      rw [zero xs (fun y m => Nat.lt_of_lt_of_le h.2 (order.1 y m)), Nat.add_zero]
      exact size _ (.head _)
    · rw [Nat.zero_add]
      exact ih order.2 (fun y m => size _ (.tail _ m))

theorem residual (P : α → α → Prop) (w : α → Nat) (s : α → Prop)
    (cert : Chain P s w) (L : Nat) (xs : List α)
    (short : ∀ ys : List α, ys.Sublist xs → ys.Pairwise P → ys.length < L)
    (order : xs.Pairwise (fun a b => w a ≤ w b)) (inside : ∀ x ∈ xs, s x) :
    xs.length < L := by
  apply short xs (.refl _)
  exact order.imp_of_mem fun {a b} ma mb le => cert a b (inside a ma) (inside b mb) le

end LinearMatroid.ChainJoin
