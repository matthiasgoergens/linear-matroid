import LinearMatroid.FaceFlow

/-! Monotonicity of every weighted Hall certificate along rounding. -/
namespace LinearMatroid.DirectedRounding
open Classical FaceFlow HalfVotes
noncomputable section
variable {α : Type}

def Valid (T : Mask (Mask α)) (w : α → Nat) (Z P : Mask α) :=
  Sub P Z ∧ ∀ x y, Z x → edge T w x y → P y

theorem enlarge (T : Mask (Mask α)) (w : α → Nat) (D : Mask α) :
    let P := plus (edge T w) D
    Valid T w (fun x => D x ∨ P x) P := by
  intro P
  refine ⟨fun _ h => Or.inr h, ?_⟩
  intro x y hx e
  rcases hx with d | ⟨u,hu,ux⟩
  · exact ⟨x,d,e⟩
  · exact ⟨u,hu,along ux e⟩

def value (Z P : Mask α) (ρ : Rat) (x : α) (c : Rat) :=
  if P x then c-ρ else if Z x then donor c ρ else 0

theorem pair (Z P : Mask α) (ρ : Rat) (x y : α) (u v t : Rat)
    (pos : 0 ≤ t) (sub : Sub P Z) (arrive : Z x → P y) :
    value Z P ρ x u + value Z P ρ y v ≤
      value Z P ρ x (u-t) + value Z P ρ y (v+t) := by
  have := sub x
  unfold value donor
  grind

def total (xs : List α) (Z P : Mask α) (ρ : Rat) (c : α → Rat) :=
  (xs.map (fun x => value Z P ρ x (c x))).sum

private theorem reorder {a b : List Rat} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; grind
  | trans _ _ h g => exact h.trans g

inductive Run (xs : List α) (w : α → Nat) :
    Nat → Mask (Mask α) → (α → Rat) → Mask (Mask α) → (α → Rat) → Prop where
  | done (T c) : Run xs w 0 T c T c
  | move {n T U V c d f} (x y : α) (rest : List α) (t : Rat)
      (part : xs.Perm (x::y::rest)) (lt : edge T w x y)
      (pos : 0 ≤ t) (keep : Sub T U)
      (src : d x = c x-t) (dst : d y = c y+t)
      (other : ∀ i ∈ rest, d i = c i)
      (next : Run xs w n U d V f) : Run xs w (n+1) T c V f

theorem preserve {xs : List α} {w : α → Nat} {n T U c d}
    (run : Run xs w n T c U d) (Z P : Mask α) (ρ : Rat)
    (valid : Valid T w Z P) :
    Valid U w Z P ∧ total xs Z P ρ c ≤ total xs Z P ρ d := by
  induction run with
  | done => exact ⟨valid,Rat.le_refl⟩
  | @move n T U V c d f x y rest t part lt pos keep src dst other next ih =>
    have ok : Valid U w Z P :=
      ⟨valid.1,fun a b h e => valid.2 a b h ⟨e.1,fun S s => e.2 S (keep S s)⟩⟩
    obtain ⟨last, gain⟩ := ih ok
    refine ⟨last,Rat.le_trans ?_ gain⟩
    have step := pair Z P ρ x y (c x) (c y) t pos valid.1 (fun z => valid.2 x y z lt)
    have perm (a : α → Rat) : total xs Z P ρ a =
        value Z P ρ x (a x) + (value Z P ρ y (a y) + total rest Z P ρ a) := by
      unfold total
      rw [reorder (part.map _)]
      simp
    have eq : total rest Z P ρ d = total rest Z P ρ c := by
      unfold total
      apply congrArg List.sum
      apply List.map_congr_left
      intro i hi
      rw [other i hi]
    rw [perm c, perm d, src, dst, eq]
    grind

/-- A public description of the two endpoints. The geometric existence
of such a proposal is separate from the comparison argument. -/
structure Scheme (α σ : Type) where
  labels : List α
  dim : σ → Nat
  tight : σ → Mask (Mask α)
  mass : σ → α → Rat
  terminal : σ → Prop
  split : ∀ s, ¬ terminal s → ∃ x y : α, x ≠ y ∧
    ∀ i j, (i = x ∧ j = y) ∨ (i = y ∧ j = x) →
    ∃ u rest t, dim u < dim s ∧ labels.Perm (i::j::rest) ∧
      (∀ A, tight s A → A j → A i) ∧ 0 ≤ t ∧ Sub (tight s) (tight u) ∧
      mass u i = mass s i-t ∧ mass u j = mass s j+t ∧
      ∀ z ∈ rest, mass u z = mass s z

inductive Tree (α σ : Type) where
  | leaf (s : σ)
  | ask (x y : α) (a b : Tree α σ)

variable {σ : Type}

def Tree.depth : Tree α σ → Nat
  | .leaf _ => 0
  | .ask _ _ a b => 1 + max a.depth b.depth

def Tree.eval (w : α → Nat) : Tree α σ → σ
  | .leaf s => s
  | .ask x y a b => if w y < w x then a.eval w else b.eval w

theorem compile (S : Scheme α σ) (s : σ) :
    ∃ tree : Tree α σ, tree.depth ≤ S.dim s ∧
      ∀ w : α → Nat, (∀ i j, w i = w j → i = j) →
        S.terminal (tree.eval w) ∧ ∃ n, n ≤ tree.depth ∧
          Run S.labels w n (S.tight s) (S.mass s)
            (S.tight (tree.eval w)) (S.mass (tree.eval w)) := by
  by_cases stop : S.terminal s
  · exact ⟨.leaf s, Nat.zero_le _,fun _ _ => ⟨stop,0,Nat.le_refl _,.done _ _⟩⟩
  obtain ⟨x,y,diff,h⟩ := S.split s stop
  obtain ⟨u,r,t,du,pa,ea,pt,ka,sa,da,oa⟩ := h x y (.inl ⟨rfl,rfl⟩)
  obtain ⟨v,q,g,dv,pb,eb,pg,kb,sb,db,ob⟩ := h y x (.inr ⟨rfl,rfl⟩)
  obtain ⟨a,ha,ra⟩ := compile S u
  obtain ⟨b,hb,rb⟩ := compile S v
  refine ⟨.ask x y a b,by simp only [Tree.depth]; omega,?_⟩
  intro w inj
  simp only [Tree.eval, Tree.depth]
  split
  · rename_i lt
    obtain ⟨z,n,hn,run⟩ := ra w inj
    exact ⟨z,n+1,by omega,.move x y r t pa ⟨lt,ea⟩ pt ka sa da oa run⟩
  · have ne : w x ≠ w y := fun e => diff (inj x y e)
    obtain ⟨z,n,hn,run⟩ := rb w inj
    exact ⟨z,n+1,by omega,.move y x q g pb ⟨by omega,eb⟩ pg kb sb db ob run⟩
termination_by S.dim s

end
end LinearMatroid.DirectedRounding
