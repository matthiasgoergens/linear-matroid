import LinearMatroid.PrefixGame

/-! A free preliminary report followed by an ordinary adaptive test.
Forecasters may be chosen separately at each leaf of a preliminary experiment. -/
namespace LinearMatroid.ProbeTickets
variable {α β : Type} [DecidableEq α] [DecidableEq β]

structure Client (α β : Type) where
  report : (α → Bool) → β
  follow : β → Test α

variable (p q : α → Bool) (B : List α) (g : Client α β → β)

def Client.hit (i : Client α β) : Bool :=
  i.report p != i.report q || detects p q B (i.follow (i.report p))

def Client.wrong (i : Client α β) : Bool := i.report p != g i

def Client.guess (i : Client α β) := i.follow (g i)

theorem forecast_loss (is : List (Client α β)) :
    (is.filter (Client.hit p q B)).length ≤
      ((is.map (Client.guess g)).filter (detects p q B)).length +
      (is.filter (Client.wrong p g)).length + (is.filter (Client.wrong q g)).length := by
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.filter_cons, apply_ite List.length, List.length_cons]
    cases a : Client.wrong p g i <;> cases c : Client.wrong q g i
    · simp [Client.wrong] at a c
      cases h : detects p q B (i.follow (g i)) <;>
        simp [Client.hit,Client.guess,a,c,h] <;> omega
    all_goals
      cases Client.hit p q B i <;> cases detects p q B (Client.guess g i) <;> simp <;> omega

theorem hint_budget {b : Nat} (pos : 0 < b) (is : List (Client α β))
    (same : path p (compile b start (is.map (Client.guess g))) =
            path q (compile b start (is.map (Client.guess g)))) :
    (is.filter (Client.hit p q B)).length ≤ b * B.length +
      (is.filter (Client.wrong p g)).length + (is.filter (Client.wrong q g)).length := by
  refine Nat.le_trans (forecast_loss p q B g is)
    (Nat.add_le_add (Nat.add_le_add ?_ (Nat.le_refl _)) (Nat.le_refl _))
  apply hall (p := p) (q := q) _ _ pos
  unfold fits
  rw [compile_path,same,← compile_path]
  exact (execute _ (initial q pos)).1.1

end LinearMatroid.ProbeTickets
