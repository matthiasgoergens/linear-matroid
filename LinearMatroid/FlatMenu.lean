import Std

/-! A sample position carries a word of letters. The total letter
count is bounded by the number of strict extensions towards the goal. -/
namespace LinearMatroid.FlatMenu
variable {σ ι β : Type}

def replay (step : ι → σ → β → σ) (s : σ) :
    List ι → List (List β) → σ
  | i::is, w::ws => replay step (w.foldl (step i) s) is ws
  | _, _ => s

structure Game (σ ι β : Type) where
  le : σ → σ → Prop
  refl : ∀ s, le s s
  trans : ∀ {s t u}, le s t → le t u → le s u
  left : σ → Nat
  step : ι → σ → β → σ
  ans : σ → ι → Prop
  goal : σ
  fix : ∀ s i, le s goal →
    (∀ u, le s u → le u goal → (ans u i ↔ ans goal i)) ∨
    ∃ b, le s (step i s b) ∧ le (step i s b) goal ∧ left (step i s b) < left s

theorem settle (G : Game σ ι β) (i : ι) (s : σ) (valid : G.le s G.goal) :
    ∃ w : List β, let t := w.foldl (G.step i) s
                  G.le s t ∧ G.le t G.goal ∧ w.length + G.left t ≤ G.left s ∧
                  ∀ u, G.le t u → G.le u G.goal → (G.ans u i ↔ G.ans G.goal i) := by
  rcases G.fix s i valid with done | ⟨b,ext,sub,dec⟩
  · exact ⟨[], G.refl s, valid, by simp, done⟩
  · obtain ⟨w,hw⟩ := settle G i _ sub
    dsimp only at hw
    refine ⟨b::w, ?_⟩
    simp only [List.foldl_cons, List.length_cons]
    exact ⟨G.trans ext hw.1, hw.2.1, by have := hw.2.2.1; omega, hw.2.2.2⟩
termination_by G.left s

/-- For fixed decoder, answer rule and start, this also handles repeated draws. -/
theorem trace (G : Game σ ι β) (xs : List ι) (s : σ) (valid : G.le s G.goal) :
    ∃ ws : List (List β), let t := replay G.step s xs ws
      ws.length = xs.length ∧ ws.flatten.length + G.left t ≤ G.left s ∧
      G.le s t ∧ G.le t G.goal ∧ ∀ i ∈ xs, G.ans t i ↔ G.ans G.goal i := by
  induction xs generalizing s with
  | nil => exact ⟨[], rfl, by simp [replay], G.refl s, valid, by simp⟩
  | cons i xs ih =>
    obtain ⟨w, hw⟩ := settle G i s valid
    dsimp only at hw
    obtain ⟨ws, hs⟩ := ih _ hw.2.1
    dsimp only at hs
    refine ⟨w::ws, ?_⟩
    simp only [replay, List.length_cons, List.flatten_cons, List.length_append]
    refine ⟨by rw [hs.1], ?_, G.trans hw.1 hs.2.2.1, hs.2.2.2.1, ?_⟩
    · have := hw.2.2.1
      have := hs.2.1
      omega
    · intro j hj
      rcases List.mem_cons.mp hj with e | h
      · subst j
        exact hw.2.2.2 _ hs.2.2.1 hs.2.2.2.1
      · exact hs.2.2.2.2 j h

/-- One-step branching for a paid deletion (killed) plus ordinary
exceptions. Passing is monotone, but reporting a target need not be. -/
theorem localStep (le : σ → σ → Prop) (next : β → σ) (left : σ → Nat)
    (s h : σ) (pass killed : σ → Prop)
    (pm : ∀ a b, le a b → pass a → pass b)
    (km : ∀ a b, le a b → killed a → killed b)
    (remove : killed h → ¬ killed s →
      ∃ b, le s (next b) ∧ le (next b) h ∧ left (next b) < left s)
    (repair : pass h → ¬ pass s →
      ∃ b, le s (next b) ∧ le (next b) h ∧ left (next b) < left s) :
    (∀ u, le s u → le u h → ((¬ killed u ∧ pass u) ↔ (¬ killed h ∧ pass h))) ∨
    ∃ b, le s (next b) ∧ le (next b) h ∧ left (next b) < left s := by
  by_cases kh : killed h
  · by_cases ks : killed s
    · exact .inl fun u su _ => by simp [kh, km s u su ks]
    · exact .inr (remove kh ks)
  by_cases ph : pass h
  · by_cases ps : pass s
    · exact .inl fun u su uh => by
        simp [kh, ph, pm s u su ps, show ¬ killed u from fun e => kh (km u h uh e)]
    · exact .inr (repair ph ps)
  exact .inl fun u _ uh => by simp [ph, show ¬ pass u from fun e => ph (pm u h uh e)]

/-- A fixed rejection witness exposes a possible update letter. -/
theorem witness {α : Type} (ok : List α → Prop)
    (down : ∀ a b, a ⊆ b → ok b → ok a)
    (bad good : List α) (paid extra : α → Prop)
    (reject : ¬ok bad) (accept : ok good)
    (remaining : ∀ x ∈ bad, ¬paid x → ¬extra x → x ∈ good) :
    ∃ x ∈ bad, paid x ∨ extra x := by
  apply Classical.byContradiction
  intro fail
  exact reject (down bad good (fun x hx =>
    remaining x hx (fun m => fail ⟨x,hx,.inl m⟩) (fun m => fail ⟨x,hx,.inr m⟩)) accept)

theorem penalty (total marked next : Nat) (sub : marked ≤ total)
    (update : next ≤ 6*(total-marked) + 3*marked) :
    next + 3*marked ≤ 6*total := by omega

end LinearMatroid.FlatMenu
