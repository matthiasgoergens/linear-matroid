import LinearMatroid.SplitRun

/-!
The true transcript is among the candidates.

`truePath forced R t` follows the request tree `t`, answering each
request for bit `d` of `x` from the actual word `R x`.  If the forced
words are the actual words of their labels, it is one of `paths`.
-/
namespace LinearMatroid.Runnable

def truePath {α : Type} (forced : Nat → Option (List Bool)) (R : Nat → List Bool) :
    Req α → List (Nat × Bool)
  | .ret _ => []
  | .ask x d k =>
    match forced x with
    | some _ => truePath forced R (k ((R x).getD d false))
    | none => (x, (R x).getD d false) :: truePath forced R (k ((R x).getD d false))

theorem true_mem {α : Type} (forced : Nat → Option (List Bool)) (R : Nat → List Bool)
    (agree : ∀ x wd, forced x = some wd → wd = R x) (t : Req α) :
    truePath forced R t ∈ paths forced t := by
  induction t with
  | ret a => simp [truePath, paths]
  | ask x d k ih =>
    cases h : forced x with
    | some wd =>
      have e := agree x wd h
      subst e
      simp only [truePath, paths, h]
      exact ih _
    | none =>
      simp only [truePath, paths, h, List.mem_append, List.mem_map]
      cases hb : (R x).getD d false
      · exact Or.inl ⟨_, by have := ih false; rw [hb] at *; exact this, rfl⟩
      · exact Or.inr ⟨_, by have := ih true; rw [hb] at *; exact this, rfl⟩

end LinearMatroid.Runnable
