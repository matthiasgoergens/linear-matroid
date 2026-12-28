import LinearMatroid.ProbeTickets

/-! The finite multiset characterisation of deterministic query depth.
Compile tickets into an ordinary comparison tree with no oracle parameter. -/
namespace LinearMatroid.ProbeTickets
variable {α : Type} [DecidableEq α] {p q : α → Bool}

def path (p : α → Bool) : Test α → List (α × Bool)
  | .done => []
  | .ask x no yes =>
    (x,p x) :: (if p x then path p yes else path p no)

def compile (b : Nat) (s : State α) : List (Test α) → Test α
  | [] => .done
  | t :: ts =>
    match next s t with
    | none => compile b s ts
    | some x =>
      let l := x :: s.credit
      if l.count x = b then
        .ask x (compile b ⟨l,(x,false)::s.answers⟩ ts)
               (compile b ⟨l,(x,true)::s.answers⟩ ts)
      else compile b ⟨l,s.answers⟩ ts

theorem compile_path (b : Nat) (s : State α) (ts : List (Test α)) :
    (run p b s ts).answers = (path p (compile b s ts)).reverse ++ s.answers := by
  induction ts generalizing s with
  | nil => simp [run,compile,path]
  | cons t ts ih =>
    change (run p b (tick p b s t) ts).answers = _
    rw [ih]
    simp only [compile,tick]
    cases next s t with
    | none => rfl
    | some x =>
      by_cases h : (x :: s.credit).count x = b
      · cases a : p x <;> simp only [pay,h,ite_true,path,a,Bool.false_eq_true,
           ite_false,List.reverse_cons,List.append_assoc,List.singleton_append]
      · simp only [pay,h,ite_false]

theorem path_split (t : Test α) (bad : path p t ≠ path q t)
    (B : List α) (sub : (path p t).map Prod.fst ⊆ B) :
    detects p q B t := by
  induction t with
  | done => exact False.elim (bad rfl)
  | ask x no yes l r =>
    have m : x ∈ B := sub (by simp [path])
    cases a : p x <;> cases c : q x <;>
      simp [path,a,c,detects,m] at bad sub ⊢
    · exact l bad (fun _ h => sub (by simp [h]))
    · exact r bad (fun _ h => sub (by simp [h]))

def solves (far : (α → Bool) → (α → Bool) → Prop) (D : Nat) (t : Test α) :=
  (∀ p, (path p t).length ≤ D) ∧ ∀ p q, far p q → path p t ≠ path q t

def overload (far : (α → Bool) → (α → Bool) → Prop) (D b : Nat)
    (ts : List (Test α)) :=
  0 < b ∧ ts.length < b*(D+1) ∧ ∀ p q, far p q → ∃ B,
    b * B.length < (ts.filter (detects p q B)).length

theorem combine {far : (α → Bool) → (α → Bool) → Prop} {D b : Nat}
    {ts : List (Test α)} (h : overload far D b ts) :
    solves far D (compile b start ts) := by
  obtain ⟨pos,len,sep⟩ := h
  constructor
  · intro p
    have l := Nat.lt_of_le_of_lt (cost p ts pos) len
    rw [compile_path] at l
    simp only [start,List.length_append,List.length_reverse,List.length_nil,Nat.add_zero] at l
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left l)
  · intro p q f same
    obtain ⟨B,c⟩ := sep p q f
    apply Nat.not_lt_of_ge (hall (p := p) (q := q) ts B pos _) c
    have u := (execute ts (initial q pos)).1.1
    unfold fits
    rw [compile_path,same,← compile_path]
    exact u

theorem exactDepth (far : (α → Bool) → (α → Bool) → Prop) (D : Nat) :
    (∃ t, solves far D t) ↔ ∃ b ts, overload far D b ts := by
  constructor
  · rintro ⟨t,a,c⟩
    refine ⟨2,List.replicate (2*D+1) t,by decide,by simp; omega,?_⟩
    intro p q f
    refine ⟨(path p t).map Prod.fst,?_⟩
    have m := path_split t (c p q f) _ (List.Subset.refl _)
    have h := a p
    simp [m]
    omega
  · rintro ⟨_,_,h⟩
    exact ⟨_, combine h⟩

end LinearMatroid.ProbeTickets
