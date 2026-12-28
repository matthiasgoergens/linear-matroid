import LinearMatroid.ConeDeletion

/-! A maximum over heads, followed by disjoint trials on the tails. -/
namespace LinearMatroid.GateTail
open Classical
noncomputable section
variable {C B : Type}

/-- Per target, pick a claim attaining the largest head minimum.
The proof only needs that any passing head makes the chosen head pass. -/
structure Menu (C B : Type) where
  choose : List C → C
  headOK : C → Prop
  tail : C → List B
  bad : B → Prop
  member : ∀ s, s ≠ [] → choose s ∈ s
  best : ∀ s c, c ∈ s → headOK c → headOK (choose s)

namespace Menu
variable (m : Menu C B)

def good (c : C) := m.headOK c ∧ ∀ b ∈ m.tail c, ¬m.bad b

def failed (c : C) := (m.tail c).filter fun b => decide (m.bad b)

def separate (c d : C) := ∀ b ∈ m.failed c, b ∉ m.tail d

def prune (s : List C) := s.filter fun d => decide (m.separate (m.choose s) d)

/-- On timeout predict yes. Check emptiness only at the start of a round. -/
def predict : Nat → List C → Prop
  | 0, _ => True
  | t+1, s => s ≠ [] ∧ m.headOK (m.choose s) ∧
      (m.failed (m.choose s) = [] ∨ predict t (m.prune s))

theorem noMiss (t : Nat) (s : List C) (c : C) (mem : c ∈ s) (g : m.good c) :
    m.predict t s := by
  have ne : s ≠ [] := fun e => by rw [e] at mem; contradiction
  induction t generalizing s with
  | zero => exact trivial
  | succ t ih =>
    have p : c ∈ m.prune s := by
      refine List.mem_filter.mpr ⟨mem, decide_eq_true ?_⟩
      intro b h a
      exact g.2 b a (of_decide_eq_true (List.mem_filter.mp h).2)
    exact ⟨ne,m.best s c mem g.1,Or.inr (ih _ p (by intro e; rw [e] at p; contradiction))⟩

/-- A positive without a satisfied claim yields t head successes with
pairwise disjoint nonempty lists of failing tail blocks. -/
theorem trials (t : Nat) (s : List C) (yes : m.predict t s)
    (none : ∀ c ∈ s, ¬m.good c) :
    ∃ l : List C, l.length = t ∧ l ⊆ s ∧ l.Pairwise m.separate ∧
      ∀ c ∈ l, m.headOK c ∧ m.failed c ≠ [] := by
  induction t generalizing s with
  | zero => exact ⟨[],by simp⟩
  | succ t ih =>
    obtain ⟨ne,h,p⟩ := yes
    have v := m.member s ne
    have fail : m.failed (m.choose s) ≠ [] := by
      intro e
      apply none _ v
      refine ⟨h,?_⟩
      intro b a u
      have z : b ∈ m.failed (m.choose s) := List.mem_filter.mpr ⟨a,decide_eq_true u⟩
      rw [e] at z
      contradiction
    have sub : m.prune s ⊆ s := fun _ a => (List.mem_filter.mp a).1
    obtain ⟨l,sz,r,d,k⟩ := ih _ (p.resolve_left fail) (fun c a => none c (sub a))
    refine ⟨m.choose s :: l, by simp [sz],List.cons_subset.mpr
      ⟨v,fun _ a => sub (r a)⟩,List.pairwise_cons.mpr ⟨?_,d⟩,?_⟩
    · exact fun _ a => of_decide_eq_true (List.mem_filter.mp (r a)).2
    · intro c a
      exact (List.mem_cons.mp a).elim (fun e => e.symm ▸ And.intro h fail) (k c)
end Menu

variable {α : Type}

/-- The head can cover arbitrarily many elements. Its size never
enters the promotion charge. F also includes x and its known successors. -/
theorem promote (m : Menu C B) (M : Rank α) (x : α) (prior : List α)
    (block : B → Mask α) (c : C) (F A : Mask α) (pass : m.headOK c)
    (sound : M.r (fun y => ¬ F y) < M.r (add x (fun y => ¬ F y)))
    (cover : m.headOK c → ∀ y ∈ prior, F y → ∃ b ∈ m.tail c, block b y)
    (detect : ∀ b, ∀ y ∈ prior, block b y → m.bad b)
    (live : A x) (gone : ∀ b ∈ m.failed c, ∀ y, block b y → ¬A y) :
    takeItem M A x prior := by
  apply ConeDeletion.promote M A F x prior live _ sound
  intro y a f
  obtain ⟨b,h,z⟩ := cover pass y a f
  exact gone b (List.mem_filter.mpr ⟨h,decide_eq_true (detect b y a z)⟩) y z

theorem disjointFailures (m : Menu C B) (t d : Nat) (s : List C)
    (yes : m.predict t s) (none : ∀ c ∈ s, ¬m.good c)
    (short : ∀ c ∈ s, (m.tail c).length ≤ d) :
    ∃ l : List C, l.length = t ∧ l ⊆ s ∧
      l.Pairwise (fun c e => ∀ b ∈ m.failed c, b ∉ m.failed e) ∧
      ∀ c ∈ l, m.headOK c ∧ m.failed c ≠ [] ∧ (m.failed c).length ≤ d := by
  obtain ⟨l,n,r,p,u⟩ := m.trials t s yes none
  refine ⟨l,n,r,p.imp ?_,?_⟩
  · intro c e h b v a
    exact h b v (List.mem_filter.mp a).1
  · intro c v
    exact ⟨(u c v).1,(u c v).2,Nat.le_trans (List.length_filter_le _ _) (short c (r v))⟩

end
end LinearMatroid.GateTail
