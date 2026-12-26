import Std

/-! One weighted histogram determines adaptive greedy lists. -/
namespace LinearMatroid.JumpHistogram
open Classical
noncomputable section
variable {α ι : Type}

/-- At the first difference, the actual head is strictly better than
every other remaining choice of the competitor. This holds when the
available alternatives can only shrink. -/
inductive Wins (r : α → Nat) : List α → List α → Prop
  | done : Wins r [] []
  | same {x a b} : Wins r a b → Wins r (x::a) (x::b)
  | diff {x y a b} : r y < r x → (∀ z ∈ b, z = x ∨ r z < r x) →
      Wins r (x::a) (y::b)

def credit (x : α) : Nat → List α → Nat
  | _, [] => 0
  | d, y::t => if y = x then d else credit x (d-1) t

theorem capped (x : α) (d) (t : List α) : credit x d t ≤ d := by
  induction t generalizing d with
  | nil => simp [credit]
  | cons y t ih =>
    specialize ih (d-1)
    rw [credit]; split <;> omega

theorem present (x : α) (d) (t : List α) (h : 0 < credit x d t) : x ∈ t := by
  induction t generalizing d with
  | nil => simp [credit] at h
  | cons y t ih =>
    rw [credit] at h
    split at h
    · simp_all
    · exact List.mem_cons.mpr (.inr (ih _ h))

/-- Losing at a key necessitates a gain at a better key. -/
theorem better {r : α → Nat} {a b : List α} (w : Wins r a b) (nd : a.Nodup)
    (d : Nat) (fit : a.length ≤ d) (x : α) (loss : credit x d a < credit x d b) :
    ∃ y ∈ a, r x < r y ∧ credit y d b < credit y d a := by
  induction w generalizing d with
  | done => omega
  | @same z a b w ih =>
    have fresh := List.nodup_cons.mp nd
    rw [credit,credit] at loss
    split at loss
    · omega
    · obtain ⟨y,m,h,e⟩ := ih fresh.2 (d-1) (by simp at fit; omega) loss
      have ne : z ≠ y := fun q => fresh.1 (q.symm ▸ m)
      exact ⟨y,by simp [m],h,by simpa [credit,ne] using e⟩
  | @diff u v a b lt lowers =>
    have ne : u ≠ x := by
      intro e
      subst x
      have := capped u d (v::b)
      simp [credit] at loss
      rw [credit] at this
      omega
    have m := present x d (v::b) (by omega)
    have h : r x < r u := by
      rcases List.mem_cons.mp m with eq | sub
      · exact eq.symm ▸ lt
      · exact (lowers _ sub).resolve_left (Ne.symm ne)
    have vn : v ≠ u := fun e => by rw [e] at lt; omega
    refine ⟨u,by simp,h,?_⟩
    simp only [credit,vn,↓reduceIte]
    have := capped u (d-1) b
    simp at fit
    omega

theorem distinct {r : α → Nat} {a b : List α} (w : Wins r a b) (nd : a.Nodup)
    (d : Nat) (fit : a.length ≤ d) (ne : a ≠ b) :
    ∃ y ∈ a, credit y d b < credit y d a := by
  induction w generalizing d with
  | done => contradiction
  | @same z a b w ih =>
    have fresh := List.nodup_cons.mp nd
    obtain ⟨y,m,e⟩ := ih fresh.2 (d-1) (by simp at fit; omega) (by grind)
    have zy : z ≠ y := fun q => fresh.1 (q.symm ▸ m)
    exact ⟨y,by simp [m],by simpa [credit,zy] using e⟩
  | @diff u v a b lt _ =>
    have vn : v ≠ u := fun e => by rw [e] at lt; omega
    refine ⟨u,by simp,?_⟩
    simp only [credit,vn,↓reduceIte]
    have := capped u (d-1) b
    simp at fit
    omega

private theorem balance (f g : ι → Nat) (rows : List ι) (i : ι) (m : i ∈ rows)
    (hi : g i < f i) (eq : (rows.map f).sum = (rows.map g).sum) :
    ∃ j ∈ rows, f j < g j := by
  apply Classical.byContradiction
  intro bad
  have all : ∀ j ∈ rows, g j ≤ f j := by grind
  have step (s : List ι) (h : ∀ j ∈ s, g j ≤ f j) :
      (s.map g).sum ≤ (s.map f).sum ∧ (i ∈ s → (s.map g).sum < (s.map f).sum) := by
    induction s with
    | nil => simp
    | cons j s ih =>
      specialize ih (fun l e => h l (by simp [e]))
      have := h j (by simp)
      simp only [List.map_cons,List.sum_cons,List.mem_cons]
      grind
  have := (step rows all).2 m
  omega

theorem decode (rows : List ι) (r : α → Nat) (top : Nat) (le : ∀ x, r x ≤ top)
    (d : ι → Nat) (a b : ι → List α)
    (win : ∀ i ∈ rows, Wins r (a i) (b i))
    (nd : ∀ i ∈ rows, (a i).Nodup)
    (fit : ∀ i ∈ rows, (a i).length ≤ d i)
    (hist : ∀ x, (rows.map fun i => credit x (d i) (a i)).sum =
      (rows.map fun i => credit x (d i) (b i)).sum) :
    ∀ i ∈ rows, a i = b i := by
  have stop (k : Nat) : ∀ x, top ≤ r x + k → ∀ i ∈ rows,
      credit x (d i) (b i) < credit x (d i) (a i) → False := by
    induction k with
    | zero =>
      intro x h i m hi
      obtain ⟨j,s,u⟩ := balance _ _ rows i m hi (hist x)
      obtain ⟨y,_,v,_⟩ := better (win j s) (nd j s) _ (fit j s) x u
      have := le y
      omega
    | succ k ih =>
      intro x h i m hi
      obtain ⟨j,s,u⟩ := balance _ _ rows i m hi (hist x)
      obtain ⟨y,_,v,w⟩ := better (win j s) (nd j s) _ (fit j s) x u
      exact ih y (by omega) j s w
  intro i m
  apply Classical.byContradiction
  intro ne
  obtain ⟨x,_,h⟩ := distinct (win i m) (nd i m) _ (fit i m) ne
  exact stop top x (by omega) i m h

end
end LinearMatroid.JumpHistogram
