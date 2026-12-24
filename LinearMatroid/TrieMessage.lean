import Std

/-! A message represents priorities available after excluding one key.
Larger priorities are later columns. -/
namespace LinearMatroid.TrieMessage
variable {κ : Type}

def offers (s : List (κ × Nat)) (k : κ) (x : Nat) :=
  ∃ p ∈ s, p.1 ≠ k ∧ x ≤ p.2

def represents (s t : List (κ × Nat)) := ∀ k x, offers s k x ↔ offers t k x

theorem bestTwo (s : List (κ × Nat)) (p q : κ × Nat)
    (hp : p ∈ s) (hq : q ∈ s)
    (first : ∀ u ∈ s, u.2 ≤ p.2)
    (second : ∀ u ∈ s, u.1 ≠ p.1 → u.2 ≤ q.2)
    (diff : q.1 ≠ p.1) : represents [p,q] s := by
  intro k x
  constructor
  · rintro ⟨u,m,e,b⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact ⟨_,hp,e,b⟩
    · exact ⟨_,hq,e,b⟩
  · rintro ⟨u,m,e,b⟩
    by_cases h : p.1 = k
    · subst k
      exact ⟨q,by simp,diff,Nat.le_trans b (second _ m e)⟩
    · exact ⟨p,by simp,h,Nat.le_trans b (first _ m)⟩

theorem bestOne (s : List (κ × Nat)) (p : κ × Nat) (hp : p ∈ s)
    (best : ∀ u ∈ s, u.2 ≤ p.2) (only : ∀ u ∈ s, u.1 = p.1) :
    represents [p] s := by
  intro k x
  constructor
  · rintro ⟨u,m,e,b⟩
    have h := List.mem_singleton.mp m
    subst u
    exact ⟨_,hp,e,b⟩
  · rintro ⟨u,m,e,b⟩
    rw [only u m] at e
    exact ⟨p,by simp,e,Nat.le_trans b (best _ m)⟩

theorem merge {s s' t t' : List (κ × Nat)} (a : represents s s')
    (b : represents t t') : represents (s++t) (s'++t') := by
  have union (u v : List (κ × Nat)) (k : κ) (x : Nat) :
      offers (u++v) k x ↔ offers u k x ∨ offers v k x := by
    constructor
    · rintro ⟨p,m,e,h⟩
      rcases List.mem_append.mp m with l | r
      · exact .inl ⟨p,l,e,h⟩
      · exact .inr ⟨p,r,e,h⟩
    · rintro (⟨p,m,e,h⟩|⟨p,m,e,h⟩)
      · exact ⟨p,List.mem_append.mpr (.inl m),e,h⟩
      · exact ⟨p,List.mem_append.mpr (.inr m),e,h⟩
  intro k x
  rw [union,union,a,b]

def cap (d : Nat) (s : List (κ × Nat)) := s.map (fun p => (p.1,min d p.2))

theorem capRule (d : Nat) (s : List (κ × Nat)) (k : κ) (x : Nat) :
    offers (cap d s) k x ↔ x ≤ d ∧ offers s k x := by
  constructor
  · rintro ⟨p,m,e,h⟩
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
    change x ≤ min d q.2 at h
    exact ⟨by omega,q,mq,e,by omega⟩
  · rintro ⟨h,p,m,e,b⟩
    exact ⟨_,List.mem_map_of_mem m,e,by simp; omega⟩

theorem capped {s t : List (κ × Nat)} (d : Nat) (h : represents s t) :
    represents (cap d s) (cap d t) := by
  intro k x
  rw [capRule,capRule,h]

end LinearMatroid.TrieMessage
