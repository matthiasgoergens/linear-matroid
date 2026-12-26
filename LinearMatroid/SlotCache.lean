import Std

namespace LinearMatroid.SlotCache

/-- A slot belongs to the suffix starting at the last zero through t. -/
def eligible (d : Nat → Nat) (i t : Nat) : Prop :=
  i < t ∧ ∀ u, i < u → u ≤ t → 0 < d u

theorem extend (d : Nat → Nat) (i t : Nat) :
    eligible d i (t+1) ↔ 0 < d (t+1) ∧ (eligible d i t ∨ i = t) := by
  constructor
  · rintro ⟨h,e⟩
    refine ⟨e _ h (by omega), ?_⟩
    by_cases eq : i = t
    · exact .inr eq
    · exact .inl ⟨by omega, fun u a b => e u a (by omega)⟩
  · rintro ⟨p,h⟩
    constructor
    · rcases h with ⟨a,_⟩ | h <;> omega
    intro u a b
    by_cases eq : u = t+1
    · rwa [eq]
    rcases h with ⟨_,e⟩ | h
    · exact e u a (by omega)
    · omega

theorem reset (d : Nat → Nat) (i t : Nat) (zero : d t = 0) :
    ¬ eligible d i t := by
  rintro ⟨h,e⟩
  have := e t h (by omega)
  omega

/-- The second scan may extend arbitrarily far left. Its amortised
cost including the first scan is at most three window lengths. -/
theorem bill (l r x before after : Nat) (hl : l < r) (hx : x < r)
    (balance : after + l = before + x) :
    (r-l) + (r-min l x-1) + after ≤ 3*(r-l) + before := by omega

structure Step where
  release : Nat
  deadline : Nat
  slot : Nat
  before : Nat
  after : Nat

theorem total (steps : List Step)
    (valid : ∀ s ∈ steps, s.release < s.deadline ∧ s.slot < s.deadline ∧
      s.after + s.release = s.before + s.slot)
    (funded : (steps.map (fun s => s.before)).sum ≤
              (steps.map (fun s => s.after)).sum) :
    (steps.map (fun s => s.deadline-s.release + (s.deadline-min s.release s.slot-1))).sum ≤
      3*(steps.map (fun s => s.deadline-s.release)).sum := by
  suffices (steps.map (fun s => s.deadline-s.release + (s.deadline-min s.release s.slot-1))).sum +
      (steps.map (fun s => s.after)).sum ≤
      3*(steps.map (fun s => s.deadline-s.release)).sum + (steps.map (fun s => s.before)).sum by omega
  clear funded
  induction steps with
  | nil => simp
  | cons s ss ih =>
    obtain ⟨l,r,x,b,a⟩ := s
    obtain ⟨hl,hx,h⟩ := valid _ List.mem_cons_self
    have := bill l r x b a hl hx h
    specialize ih (fun s hs => valid s (List.mem_cons_of_mem _ hs))
    simp only [List.map_cons, List.sum_cons]
    omega

end LinearMatroid.SlotCache
