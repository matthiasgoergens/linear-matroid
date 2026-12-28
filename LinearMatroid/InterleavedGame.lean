import LinearMatroid.ProbeTickets

/-! Interleaved comparisons and reports. A trace can process waiting clients in
any order. A report step logs its actual request and the surrogate reply. -/
namespace LinearMatroid.ProbeTickets.Interleaved
variable {α β : Type} [DecidableEq α] [DecidableEq β]

abbrev Report (α β : Type) := (α → Bool) → β

inductive Program (α β : Type) where
  | done
  | ask (x : α) (no yes : Program α β)
  | hint (r : Report α β) (k : β → Program α β)

inductive Pause (α β : Type) where
  | done
  | ticket (x : α)
  | wait (r : Report α β) (k : β → Program α β)

def advance (s : State α) : Program α β → Pause α β
  | .done => .done
  | .hint r k => .wait r k
  | .ask x no yes =>
    match s.answers.lookup x with
    | none => .ticket x
    | some false => advance s no
    | some true => advance s yes

def hit (p q : α → Bool) (B : List α) : Program α β → Bool
  | .done => false
  | .hint r k => r p != r q || hit p q B (k (r p))
  | .ask x no yes => B.contains x &&
    (p x != q x || if p x then hit p q B yes else hit p q B no)

def bad (p q : α → Bool) (z : Report α β × β) :=
  z.1 p != z.2 || z.1 q != z.2

def pending (p q : α → Bool) (B : List α) : Pause α β → Prop
  | .done => False
  | .ticket x => x ∈ B
  | .wait r k => ∀ y, bad p q (r,y) = true ∨ hit p q B (k y) = true

variable {p q : α → Bool} {s : State α} {b : Nat}

theorem progress (hp : fits p s) (hq : fits q s) (B : List α)
    (t : Program α β) (h : hit p q B t) : pending p q B (advance s t) := by
  induction t with
  | done => simp [hit] at h
  | hint r k _ =>
    intro y
    by_cases a : r p = y
    · by_cases c : r q = y
      · exact Or.inr (by simpa [hit,a,c] using h)
      · exact Or.inl (by simp [bad,c])
    · exact Or.inl (by simp [bad,a])
  | ask x no yes l r =>
    unfold advance
    split
    · simpa [pending] using (Bool.and_eq_true _ _ |>.mp h).1
    · rename_i e
      apply l
      simpa [hit,agreed hp x _ e,agreed hq x _ e] using (Bool.and_eq_true _ _ |>.mp h).2
    · rename_i e
      apply r
      simpa [hit,agreed hp x _ e,agreed hq x _ e] using (Bool.and_eq_true _ _ |>.mp h).2

omit [DecidableEq β] in
theorem freshTicket {t : Program α β} {x : α} (e : advance s t = .ticket x) :
    s.answers.lookup x = none := by
  induction t with
  | done | hint => simp [advance] at e
  | ask y no yes l r =>
    unfold advance at e
    split at e
    · simp at e; subst y; assumption
    · exact l e
    · exact r e

inductive Trace (p : α → Bool) (b : Nat) : State α → List (Program α β) →
    State α → List (Report α β × β) → Prop where
  | nil {s0} : Trace p b s0 [] s0 []
  | stop {s0 t ts u zs} : advance s0 t = .done → Trace p b s0 ts u zs →
      Trace p b s0 (t :: ts) u zs
  | debit {s0 t ts u zs x} : advance s0 t = .ticket x → Trace p b (pay p b s0 x) ts u zs →
      Trace p b s0 (t :: ts) u zs
  | guess {s0 t ts u zs r k y} : advance s0 t = .wait r k → Trace p b s0 (k y :: ts) u zs →
      Trace p b s0 (t :: ts) u ((r,y) :: zs)
  | reorder {s0 ts us u zs} : ts.Perm us → Trace p b s0 us u zs → Trace p b s0 ts u zs

variable {ts : List (Program α β)} {u : State α} {zs : List (Report α β × β)}

omit [DecidableEq β] in
theorem budget (a : Trace p b s ts u zs) (h : sound p b s) :
    sound p b u ∧ u.credit.length ≤ s.credit.length + ts.length := by
  induction a with
  | nil => exact ⟨h,by simp⟩
  | stop _ _ ih => exact ⟨(ih h).1,by simp; have := (ih h).2; omega⟩
  | guess _ _ ih => exact ih h
  | reorder e _ ih => rw [e.length_eq]; exact ih h
  | debit e _ ih =>
    obtain ⟨hu,c⟩ := ih (fund h _ (freshTicket e))
    refine ⟨hu,?_⟩
    unfold pay at c
    dsimp only at c
    split at c <;> simp at c ⊢ <;> omega

theorem account (a : Trace p b s ts u zs) (h : sound p b s) (f : fits q u)
    (B : List α) : fits q s ∧ here B s + (ts.filter (hit p q B)).length ≤
      here B u + (zs.filter (bad p q)).length := by
  induction a with
  | nil => exact ⟨f,by simp⟩
  | reorder e _ ih => rw [(e.filter _).length_eq]; exact ih h f
  | stop e _ ih =>
    obtain ⟨g,c⟩ := ih h f
    refine ⟨g,?_⟩
    rw [List.filter_cons]
    split
    · have z := progress h.1 g B _ (by assumption)
      rw [e] at z
      exact False.elim z
    · exact c
  | guess e _ ih =>
    rename_i s t ts u zs r k y prev
    obtain ⟨g,c⟩ := ih h f
    refine ⟨g,?_⟩
    have z : hit p q B t → bad p q (r,y) ∨ hit p q B (k y) := by
      intro m
      have d := progress h.1 g B t m
      rw [e] at d
      exact d y
    cases x : hit p q B t <;> cases j : bad p q (r,y) <;> cases l : hit p q B (k y) <;>
      simp [x,j,l] at z c ⊢ <;> omega
  | debit e _ ih =>
    rename_i s t ts u zs x prev
    obtain ⟨g,c⟩ := ih (fund h _ (freshTicket e)) f
    have w : fits q s := by
      intro z m
      apply g
      unfold pay
      dsimp only
      split <;> simp [m]
    refine ⟨w,?_⟩
    rw [List.filter_cons]
    split
    · rename_i m
      have d := progress h.1 w B t m
      rw [e] at d
      have j : x ∈ B := d
      unfold pay here at c
      dsimp only at c
      split at c <;> simp [j] at c <;> simp [here] <;> omega
    · unfold pay here at c
      dsimp only at c
      split at c <;> simp [List.filter_cons] at c <;> split at c <;> simp [here] at * <;> omega

theorem interleaved (a : Trace p b start ts u zs) (pos : 0 < b)
    (f : fits q u) (B : List α) :
    b*u.answers.length ≤ ts.length ∧
    (ts.filter (hit p q B)).length ≤ b*B.length + (zs.filter (bad p q)).length := by
  have h := initial p pos
  obtain ⟨g,c⟩ := budget a h
  constructor
  · have l := lower _ u.credit g.2.1 (b := b) (by
      intro x hx
      apply Nat.le_of_not_gt
      intro lt
      have e := List.lookup_eq_none_iff.mp ((g.2.2 x).2.mpr lt)
      obtain ⟨y,m,eq⟩ := List.mem_map.mp hx
      specialize e y m
      simp [eq] at e)
    rw [List.length_map] at l
    exact Nat.le_trans l (by simpa [start] using c)
  · have t := (account a h f B).2
    apply Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) t)
    apply Nat.add_le_add _ (Nat.le_refl _)
    apply DisagreementClock.shared B _ b
    · intro x hx
      simpa using (List.mem_filter.mp hx).2
    · intro x _
      exact Nat.le_trans (List.Sublist.count_le x List.filter_sublist) (g.2.2 x).1

end LinearMatroid.ProbeTickets.Interleaved
