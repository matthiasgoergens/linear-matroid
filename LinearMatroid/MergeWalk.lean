import LinearMatroid.PriceMerge

/-! Exchanges toward the incoming forecast and amortised movement. -/
namespace LinearMatroid.MergeWalk
open Classical QuarterReplay
noncomputable section
variable {α : Type}

def blocks (F : Mask (Mask α)) (x y : α) := ∀ S, F S → S x → S y

/-- A smallest tight set containing x minus a largest one avoiding x. -/
theorem region (F G : Mask (Mask α))
    (full : F (fun _ => True)) (empty : G (fun _ => False))
    (cap : ∀ A B, F A → F B → F (meet A B))
    (cup : ∀ A B, G A → G B → G (join A B)) (x : α) (xs : List α) :
    ∃ A B, F A ∧ G B ∧ diff A B x ∧ ∀ y ∈ xs, diff A B y →
      blocks F x y ∧ blocks G y x := by
  induction xs with
  | nil => exact ⟨_,_,full,empty,⟨trivial,id⟩,by simp⟩
  | cons y xs ih =>
    obtain ⟨A,B,a,b,hx,h⟩ := ih
    by_cases g : blocks F x y
    · by_cases k : blocks G y x
      · refine ⟨A,B,a,b,hx,?_⟩
        intro z mem hz
        rcases List.mem_cons.mp mem with rfl | m
        · exact ⟨g,k⟩
        · exact h z m hz
      · unfold blocks at k
        obtain ⟨U,u,j,l⟩ : ∃ U, G U ∧ U y ∧ ¬U x := by clear cap cup; grind
        refine ⟨A,join B U,a,cup B U b u,⟨hx.1,fun e => e.elim hx.2 l⟩,?_⟩
        intro z mem hz
        rcases List.mem_cons.mp mem with rfl | m
        · exact (hz.2 (Or.inr j)).elim
        · exact h z m ⟨hz.1,fun e => hz.2 (.inl e)⟩
    · unfold blocks at g
      obtain ⟨U,u,j,l⟩ : ∃ U, F U ∧ U x ∧ ¬U y := by clear cap cup; grind
      refine ⟨meet A U,B,cap A U a u,b,⟨⟨hx.1,j⟩,hx.2⟩,?_⟩
      intro z mem hz
      rcases List.mem_cons.mp mem with rfl | m
      · exact (l hz.1.2).elim
      · exact h z m ⟨hz.1.1,hz.2⟩

structure Window (α : Type) where
  xs : List α
  full : ∀ i, i ∈ xs
  valid : Mask (Mask α)
  closed : ∀ A B, valid A → valid B → valid (meet A B) ∧ valid (join A B)
  upper : Mask (Mask α)
  lower : Mask (Mask α)
  hi : ∀ A, upper A → valid A
  lo : ∀ A, lower A → valid A
  top : upper (fun _ => True)
  bot : upper (fun _ => False)
  uc : ∀ A B, upper A → upper B → upper (meet A B) ∧ upper (join A B)
  lc : ∀ A B, lower A → lower B → lower (meet A B) ∧ lower (join A B)
  c : α → Int
  e : α → Int
  t : Int
  eq : mass xs c (fun _ => True) = mass xs e (fun _ => True)
  ceil : ∀ A, upper A → mass xs c A ≤ mass xs e A
  floor : ∀ A, valid A → mass xs c A ≤ mass xs e A + t
  tight : ∀ A, lower A → mass xs c A = mass xs e A + t

namespace Window
variable (W : Window α)

theorem add (x : α) (h : W.e x < W.c x) :
    ∃ y, W.c y < W.e y ∧ blocks W.upper x y ∧ blocks W.lower y x := by
  let G : Mask (Mask α) := fun U => W.lower U ∨ U = (fun _ => False)
  have cl : ∀ A B, G A → G B → G (join A B) := by
    rintro A B (a|rfl) (b|rfl)
    · exact .inl (W.lc _ _ a b).2
    all_goals unfold G QuarterReplay.join; simp [*]
  obtain ⟨A,B,a,b,hx,m⟩ := region W.upper G W.top (.inr rfl)
    (fun A B u v => (W.uc A B u v).1) cl x W.xs
  apply Classical.byContradiction
  intro bad
  have le (i) (h : diff A B i) : W.e i ≤ W.c i := by
    obtain ⟨p,q⟩ := m i (W.full i) h
    exact Int.le_of_not_gt fun l => bad ⟨i,l,p,fun S s => q S (.inl s)⟩
  have lt := (QuarterReplay.compare W.xs W.e W.c _ le).2 x (W.full x) hx h
  have := split W.xs W.c A B
  have := split W.xs W.e A B
  rcases b with b | rfl
  · have := W.tight B b
    have := W.floor _ (W.closed _ _ (W.hi A a) (W.lo B b)).2
    omega
  · unfold QuarterReplay.diff at lt; simp at lt
    exact (Int.not_lt_of_ge (W.ceil A a)) lt

theorem drop (x : α) (h : W.c x < W.e x) :
    ∃ y, W.e y < W.c y ∧ blocks W.upper y x ∧ blocks W.lower x y := by
  let F : Mask (Mask α) := fun U => W.lower U ∨ U = (fun _ => True)
  have cl : ∀ A B, F A → F B → F (meet A B) := by
    rintro A B (a|rfl) (b|rfl)
    · exact .inl (W.lc _ _ a b).1
    all_goals unfold F QuarterReplay.meet; simp [*]
  obtain ⟨A,B,a,b,hx,m⟩ := region F W.upper (.inr rfl) W.bot cl
    (fun A B u v => (W.uc A B u v).2) x W.xs
  apply Classical.byContradiction
  intro bad
  have le (i) (h : diff A B i) : W.c i ≤ W.e i := by
    obtain ⟨p,q⟩ := m i (W.full i) h
    exact Int.le_of_not_gt fun l => bad ⟨i,l,q,fun S s => p S (.inl s)⟩
  have lt := (QuarterReplay.compare W.xs W.c W.e _ le).2 x (W.full x) hx h
  have := split W.xs W.c A B
  have := split W.xs W.e A B
  rcases a with a | rfl
  · have := W.tight A a
    have := W.floor _ (W.closed _ _ (W.lo A a) (W.hi B b)).1
    omega
  · have := W.eq
    have := W.ceil B b
    have m : meet (fun _ => True) B = B := by funext i; simp [meet]
    simp only [m] at *
    omega

end Window

/-- A run on one label. The first cost counts flips in the running
answer, the second flips in the proposals. -/
def change (x y : Bool) : Nat := if x = y then 0 else 1

inductive Trace : Bool → Bool → Bool → Bool → Nat → Nat → Prop where
  | start (d c) : Trace d c d c 0 0
  | step {d c u v a b i j} (prior : Trace d c u v i j)
      (toward : a = u ∨ a = b) :
      Trace d c a b (i + change u a) (j + change v b)

theorem charge {d c a b : Bool} {i j : Nat} (h : Trace d c a b i j) :
    i + change a b ≤ j + change d c := by
  induction h with
  | start => simp
  | @step u v a b i j _ toward ih =>
    have eq : change u a + change a b = change u b := by
      rcases toward with rfl | rfl <;> simp [change]
    have tri : change u b ≤ change u v + change v b := by unfold change; grind
    omega

end
end LinearMatroid.MergeWalk
