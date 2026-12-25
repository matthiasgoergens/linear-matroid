import LinearMatroid.CellSpan

/-! A fixed cell rank whose every spanning certificate determines the
answer must pay at least one unit per edge of the answer adjacency graph.
A vertex is an answer, a cell is one directed comparison. -/
namespace LinearMatroid.SpanBarrier
open CellSpan
variable {α β : Type}

structure Scheme (α β : Type) where
  r : Mask α → Nat
  mono : ∀ A B, Sub A B → r A ≤ r B
  dr : ∀ A B x, Sub A B → r (add x B) + r A ≤ r (add x A) + r B
  decode : Mask α → β
  core : β → Mask α

variable (s : Scheme α β)

/-- The witness order for this endpoint consists of the common
comparisons U and one additional cell e. -/
def Endpoint (v : β) (U : Mask α) (e : α) :=
  s.core v e ∧ Sub (s.core v) (add e U) ∧
  (∀ H, Sub H (add e U) → s.r H = s.r (add e U) → s.decode H = v)

def cost (a : β × α) := inside s.r a.2 (s.core a.1)

theorem free {v : β} {U : Mask α} {e : α} (h : Endpoint s v U e)
    (zero : cost s (v,e) = 0) : s.decode U = v := by
  let D : Mask α := fun x => s.core v x ∧ x ≠ e
  have sub : Sub D U := by
    intro x hx
    exact (h.2.1 x hx.1).resolve_left hx.2
  have eq : add e D = s.core v := by
    funext x; apply propext
    have := h.1
    simp [D,add]; grind
  have t := s.dr D U e sub
  rw [eq] at t
  change s.r (s.core v) - s.r D = 0 at zero
  have up : Sub U (add e U) := fun x hx => Or.inr hx
  exact h.2.2 U up (by have := s.mono _ _ up; omega)

def Adj (a b : β × α) :=
  a.1 ≠ b.1 ∧ ∃ U, Endpoint s a.1 U a.2 ∧ Endpoint s b.1 U b.2

theorem charge {a b : β × α} (h : Adj s a b) : 1 ≤ cost s a + cost s b := by
  obtain ⟨ne,U,l,r⟩ := h
  apply Classical.byContradiction
  intro bad
  exact ne ((free s l (by change cost s a = 0; omega)).symm.trans
    (free s r (by change cost s b = 0; omega)))

def darts (row : β → List α) (vs : List β) :=
  vs.flatMap (fun v => (row v).map (fun e => (v,e)))

theorem capacity (row : β → List α) (vs : List β)
    (nd : ∀ v ∈ vs, (row v).Nodup) :
    ((darts row vs).map (cost s)).sum ≤ (vs.map (fun v => s.r (s.core v))).sum := by
  induction vs with
  | nil => simp [darts]
  | cons v vs ih =>
    have h := losses s.r s.mono s.dr (s.core v) (fun _ => False)
      (by intro x; simp) (row v) (nd v (by simp)) (by simp)
    have t : bill (inside s.r) (row v) (s.core v) ≤ s.r (s.core v) := by omega
    simp only [darts,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_map,List.map_cons,List.sum_cons]
    exact Nat.add_le_add t (ih (fun w hw => nd w (by simp [hw])))

/-- Count both directions of each edge. Reversal permutes the darts. -/
theorem density (row : β → List α) (vs : List β)
    (nd : ∀ v ∈ vs, (row v).Nodup) (rev : β × α → β × α)
    (perm : ((darts row vs).map rev).Perm (darts row vs))
    (witness : ∀ a ∈ darts row vs, Adj s a (rev a)) :
    (darts row vs).length ≤ 2 * (vs.map (fun v => s.r (s.core v))).sum := by
  have pair (D : List (β × α)) (h : ∀ a ∈ D, Adj s a (rev a)) :
      D.length ≤ (D.map (cost s)).sum + ((D.map rev).map (cost s)).sum := by
    induction D with
    | nil => simp
    | cons a D ih =>
      obtain ⟨x,y⟩ := List.forall_mem_cons.mp h
      have := charge s x
      specialize ih y
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have h := pair _ witness
  have sums {xs ys : List Nat} (p : xs.Perm ys) : xs.sum = ys.sum := by
    induction p with
    | nil => rfl
    | cons | swap | trans => (try simp only [List.sum_cons] at *) <;> omega
  have same := sums (perm.map (cost s))
  have := capacity s row vs nd
  omega

end LinearMatroid.SpanBarrier
