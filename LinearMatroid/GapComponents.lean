import LinearMatroid.DotCells

/-! Independent choices on the inclusion components of strict rank gaps. -/
namespace LinearMatroid.GapComponents
open Classical InversionMatch DotCells
noncomputable section
variable {α : Type} {M R : Rank α} {pick : Mask α → Prop}

def gap (M R : Rank α) (S : Mask α) := M.r S < R.r S

structure Patch (M R : Rank α) (pick : Mask α → Prop) : Prop where
  lower : ∀ S, M.r S ≤ R.r S
  agree : ∀ {S T}, Sub S T → gap M R S → gap M R T → (pick S ↔ pick T)

def value (M R : Rank α) (pick : Mask α → Prop) (S : Mask α) :=
  if pick S then M.r S else R.r S

variable (h : Patch M R pick)
include h

theorem bounds (S : Mask α) : M.r S ≤ value M R pick S ∧ value M R pick S ≤ R.r S := by
  have := h.lower S
  unfold value
  split <;> omega

theorem high {S T : Mask α} (away : M.r S < value M R pick S)
    (nested : Sub S T ∨ Sub T S) : value M R pick T = R.r T := by
  have gs : gap M R S := Nat.lt_of_lt_of_le away (bounds h S).2
  have no : ¬ pick S := fun e => by simp [value,e] at away
  by_cases gt : gap M R T
  · have f : pick S ↔ pick T := nested.elim (fun s => h.agree s gs gt)
      (fun s => (h.agree s gt gs).symm)
    simp [value,mt f.mpr no]
  unfold gap at gt
  have := bounds h T
  omega

def splice (h : Patch M R pick) : Rank α where
  r := value M R pick
  zero := by simp [value,M.zero,R.zero]
  step x S := by
    have a := M.step x S
    have b := R.step x S
    have c := bounds h S
    have d := bounds h (add x S)
    have s : Sub S (add x S) := fun _ => Or.inr
    by_cases u : M.r S < value M R pick S
    · have := high h u (Or.inl s)
      rw [this, high h u (T := S) (Or.inl (fun _ t => t))]
      exact b
    by_cases v : M.r (add x S) < value M R pick (add x S)
    · have := high h v (Or.inr s)
      omega
    omega
  diminish x A B sub := by
    have ab : Sub A (add x B) := fun z e => Or.inr (sub z e)
    have ax : Sub A (add x A) := fun _ => Or.inr
    have bx : Sub B (add x B) := fun _ => Or.inr
    have xx : Sub (add x A) (add x B) := fun z e => e.imp_right (sub z)
    have rl := R.diminish x A B sub
    have ml := M.diminish x A B sub
    have u := bounds h (add x A)
    have v := bounds h B
    have w := bounds h (add x B)
    have z := bounds h A
    by_cases a : M.r A < value M R pick A
    · rw [high h a (Or.inl ax), high h a (Or.inl sub)]
      omega
    by_cases b : M.r (add x B) < value M R pick (add x B)
    · rw [high h b (Or.inr xx), high h b (Or.inr bx)]
      omega
    omega

variable (xs : List α) (full : ∀ x, x ∈ xs)
include xs full

theorem locate (p : Order α) (i : Nat)
    (g : gap M R (fun z => p.pos z < i)) :
    gap M R (win R p) ∧ (pick (fun z => p.pos z < i) ↔ pick (win R p)) := by
  have a : Sub (pre p i (win R p)) (fun z => p.pos z < i) := fun _ t => t.2
  have b : Sub (pre p i (win R p)) (win R p) := fun _ t => t.1
  have c : gap M R (pre p i (win R p)) := by
    unfold gap
    rw [prefRank]
    exact Nat.lt_of_le_of_lt (HiddenHierarchy.mono M xs full a) g
  have d := winnerGap M R p i c
  exact ⟨d,(h.agree a c g).symm.trans (h.agree b c d)⟩

/-- Solve the relaxed problem once. Its unordered answer chooses the only
component that can matter, simultaneously for every compatible order. -/
theorem solve (p : Order α) (choose : gap M R (win R p) → pick (win R p)) :
    win (splice h) p = win M p := by
  have eq (i : Nat) : (splice h).r (fun z => p.pos z < i) = M.r (fun z => p.pos z < i) := by
    change value M R pick _ = _
    by_cases g : gap M R (fun z => p.pos z < i)
    · have t := locate h xs full p i g
      simp [value,t.2.mpr (choose t.1)]
    unfold gap at g
    have := bounds h (fun z => p.pos z < i)
    omega
  funext x
  have a : add x (fun z => p.pos z < p.pos x) = fun z => p.pos z < p.pos x + 1 := by
    funext z
    have e : z = x ↔ p.pos z = p.pos x := ⟨fun g => g ▸ rfl,fun g => p.inj g⟩
    simp only [add,e]
    apply propext
    omega
  unfold win
  simp only [a,eq]

end
end LinearMatroid.GapComponents

namespace LinearMatroid.GapComponents
variable {α ι : Type}

/-- Ordinary basis exchange axiom on predicates. -/
def swap (X : Mask α) (x y : α) : Mask α := fun z => z = y ∨ (X z ∧ z ≠ x)

def Exchange (B : Mask α → Prop) :=
  ∀ X Y, B X → B Y → ∀ x, X x → ¬Y x →
    ∃ y, Y y ∧ ¬X y ∧ B (swap X x y)

def combined (R : Mask α → Prop) (F : ι → Mask α → Prop) (X : Mask α) :=
  R X ∧ ∀ i, F i X

/-- For fixed X and departing x all rejected candidates must fail
the same test. This suffices because they form a clique of exchanges. -/
theorem glue {R : Mask α → Prop} {F : ι → Mask α → Prop}
    (base : Exchange R) (localEx : ∀ i, Exchange (F i))
    (sub : ∀ i X, F i X → R X)
    (sep : ∀ X x y z i j, R (swap X x y) → R (swap X x z) →
      ¬F i (swap X x y) → ¬F j (swap X x z) → i = j) :
    Exchange (combined R F) := by
  intro X Y a b x hx hy
  obtain ⟨y,u,v,w⟩ := base X Y a.1 b.1 x hx hy
  by_cases h : ∀ i, F i (swap X x y)
  · exact ⟨y,u,v,w,h⟩
  obtain ⟨i,bad⟩ := Classical.not_forall.mp h
  obtain ⟨z,p,q,r⟩ := localEx i X Y (a.2 i) (b.2 i) x hx hy
  have good := sub i _ r
  refine ⟨z,p,q,good,fun j => ?_⟩
  apply Classical.byContradiction
  intro k
  have e := sep X x y z i j w good bad k
  exact k (e ▸ r)

/-- Only the solver excluding the observed failure is needed.
The step relation can be directed towards the relaxed optimum. -/
theorem oneCall {β : Type} {F : ι → β → Prop} {best ans : β} {i : ι}
    {step better : β → β → Prop}
    (improve : ∀ x, x ≠ best → ∃ y, step x y ∧ better y x)
    (sep : ∀ x y j, step x y → ¬F j x → ¬F i y → j = i)
    (miss : ¬F i best) (ok : F i ans) (opt : ∀ y, F i y → ¬better y ans) :
    (∀ j, F j ans) ∧ ∀ y, (∀ j, F j y) → ¬better y ans := by
  refine ⟨fun j => ?_, fun y hy => opt y (hy i)⟩
  apply Classical.byContradiction
  intro fail
  obtain ⟨y,s,b⟩ := improve ans (fun e => miss (e ▸ ok))
  have e := sep ans y j s fail (fun h => opt y h b)
  exact fail (e.symm ▸ ok)

end LinearMatroid.GapComponents

namespace LinearMatroid.GapComponents
open Classical LocalOrder
variable {α : Type} {M R F G : Rank α} {A B : Mask α}

private theorem augment (R : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (s : Sub A B) (lt : R.r A < R.r B) : ∃ x, B x ∧ R.r A < R.r (add x A) := by
  apply Classical.byContradiction
  intro no
  have z (t : List α) : tally (LocalOrder.pick R A B) t = 0 := by
    induction t with
    | nil => rfl
    | cons x t ih =>
      have lost : ¬ LocalOrder.pick R A B x t :=
        fun w => no ⟨x,w.1,Rank.smaller (fun _ => Or.inl) w.2⟩
      simp [tally,lost,ih]
  have e : pool A B xs = B := by
    funext x
    simp only [pool,seen,full,true_and]
    exact propext ⟨fun h => h.elim (s x) id, Or.inr⟩
  have t := total R A B xs
  rw [e,z] at t
  omega

/-- It is impossible to choose opposite ends of a comparable pair
differently if both complementary rank choices are legal. -/
private theorem incompatible (xs : List α) (full : ∀ x, x ∈ xs)
    (choices : ∀ S, (F.r S = M.r S ∧ G.r S = R.r S) ∨
      (G.r S = M.r S ∧ F.r S = R.r S))
    (s : Sub A B) (a : gap M R A) (b : gap M R B)
    (l : F.r A = M.r A ∧ G.r A = R.r A)
    (u : G.r B = M.r B) : False := by
  suffices claim : ∀ d : Nat, ∀ S, Sub S B → M.r S < R.r S →
      F.r S = M.r S → G.r S = R.r S → R.r B ≤ R.r S + d → False by
    exact claim (R.r B) A s a l.1 l.2 (by omega)
  unfold gap at b
  intro d
  induction d with
  | zero =>
    intro S h _ _ g k
    have := HiddenHierarchy.mono G xs full h
    omega
  | succ d ih =>
    intro S h strict f g k
    have := HiddenHierarchy.mono G xs full h
    obtain ⟨x,hx,inc⟩ := augment R xs full h (by omega)
    have := M.step x S
    have := F.step x S
    rcases choices (add x S) with good | bad
    · exact ih (add x S) (fun z hz => hz.elim (fun e => e.symm ▸ hx) (h z))
        (by omega) good.1 good.2 (by omega)
    · omega

theorem finest (xs : List α) (full : ∀ x, x ∈ xs)
    (choices : ∀ S, (F.r S = M.r S ∧ G.r S = R.r S) ∨
      (G.r S = M.r S ∧ F.r S = R.r S))
    (s : Sub A B) (a : gap M R A) (b : gap M R B) :
    F.r A = M.r A ↔ F.r B = M.r B := by
  constructor
  · intro l
    rcases choices B with w | w
    · exact w.1
    rcases choices A with v | v
    · exact False.elim (incompatible xs full choices s a b v w.1)
    · unfold gap at a
      omega
  · intro u
    rcases choices A with v | v
    · exact v.1
    exact False.elim (incompatible (F := G) (G := F) xs full
      (fun S => (choices S).symm) s a b v u)
end LinearMatroid.GapComponents
