import LinearMatroid.ProjectedShore
import LinearMatroid.SwapQueries

/-! Disjoint maxima on a minimal layer above a basis. -/
namespace LinearMatroid.ShoreMaxima
open SwapComponents ProjectedShore
variable {α : Type} {M : Rank α} {P : α → α → Prop} {B : Mask α}
  {x w : α} {u : α → Nat}

/-- Fundamental support, expressed by the basis subsets spanning x. -/
def support (M : Rank α) (B : Mask α) (x : α) (D : Mask α) :=
  Sub D B ∧ ∀ A, Sub A B → (M.r (add x A) = M.r A ↔ Sub D A)

def front (P : α → α → Prop) (B : Mask α) (x : α) :=
  ¬ B x ∧ ∀ z, P z x → B z

def choices (P : α → α → Prop) (D : Mask α) (x w : α) :=
  D w ∧ ¬ P w x ∧ ∀ y, D y → ¬ P w y

def cut (P : α → α → Prop) (B : Mask α) (w : α) : Mask α :=
  fun z => B z ∧ z ≠ w ∧ ¬ P w z

theorem pivot (tr : ∀ a b c, P a b → P b c → P a c)
    (f : front P B x) {D : Mask α} (s : support M B x D) (c : choices P D x w) :
    avail P (cut P B w) x ∧ drops M (cut P B w) w x := by
  have h := (s.2 (cut P B w) (fun _ hz => hz.1)).mp
  have fail : M.r (add x (cut P B w)) ≠ M.r (cut P B w) :=
    fun e => (h e w c.1).2.1 rfl
  have := M.step x (cut P B w)
  refine ⟨⟨fun a => f.1 a.1, fun z hz => ⟨f.2 z hz, ?_, fun p => c.2.1 (tr _ _ _ p hz)⟩⟩,
    by omega, (s.2 _ ?_).mpr ?_⟩
  · intro e; exact c.2.1 (e ▸ hz)
  · intro y hy
    exact hy.elim (fun e => e.symm ▸ s.1 w c.1) (fun h => h.1)
  · intro y hy
    by_cases eq : y = w
    · exact Or.inl eq
    · exact Or.inr ⟨s.1 y hy,eq,c.2.2 y hy⟩

theorem disjoint (tr : ∀ a b c, P a b → P b c → P a c)
    (ib : ideal P B) (cov : FreeShore.covers M P B)
    {y : α} (fx : front P B x) (fy : front P B y)
    {D E : Mask α} (sx : support M B x D) (sy : support M B y E)
    (cx : choices P D x w) (cy : choices P E y w) : x = y := by
  obtain ⟨ax,dx⟩ := pivot tr fx sx cx
  obtain ⟨ay,dy⟩ := pivot tr fy sy cy
  apply ProjectedShore.unique B cov _ ax ay fx.1 fy.1 dx dy
  intro a b ab hb
  exact ⟨ib _ _ ab hb.1,fun e => hb.2.2 (e ▸ ab),fun p => hb.2.2 (tr _ _ _ p ab)⟩

/-- The full answer is obtained by the basis-only predecessor test. -/
theorem test (xs : List α) (ord : order P xs) (full : ∀ z, z ∈ xs)
    (ib : ideal P B) (cov : FreeShore.covers M P B) (ok : valid P u)
    (f : front P B x) {D : Mask α} (s : support M B x D) :
    win M u x ↔ ¬ ∀ y, D y → u y < u x := by
  let A : Mask α := fun z => u z < u x
  let J : Mask α := fun z => B z ∧ A z
  have a : ideal P A := fun z t h b => Nat.lt_trans (ok.2 _ _ h) b
  have j : ideal P J := fun z t h b => ⟨ib _ _ h b.1,a _ _ h b.2⟩
  have ax : avail P A x := ⟨Nat.lt_irrefl _,fun z h => ok.2 _ _ h⟩
  have jx : avail P J x := ⟨fun h => f.1 h.1,fun z h => ⟨f.2 _ h,ax.2 _ h⟩⟩
  have t := local_decision (M:=M) (fun z h => Nat.lt_irrefl _ (ok.2 z z h))
    xs ord full x A J a ax j jx (fun y e =>
      ⟨fun h => ⟨(cov x y e).resolve_left f.1,h⟩,fun h => h.2⟩)
  have sub : Sub D J ↔ ∀ y, D y → u y < u x :=
    ⟨fun h y d => (h y d).2,fun h y d => ⟨s.1 _ d,h y d⟩⟩
  have h := (s.2 J (fun _ b => b.1)).trans sub
  have := M.step x J
  change M.r A < M.r (add x A) ↔ _
  grind

/-- If a support beats the test, its last member survives the filtering. -/
theorem lastChoice (ok : valid P u) {D : Mask α} (dw : D w)
    (last : ∀ y, D y → u y ≤ u w) (dear : u x < u w) :
    choices P D x w :=
  ⟨dw,fun h => Nat.lt_asymm dear (ok.2 _ _ h),
   fun y dy h => Nat.not_lt_of_ge (last y dy) (ok.2 _ _ h)⟩

/-- When x wins, the maximum of the filtered support is a circuit loser. -/
theorem victim (ok : valid P u) {D : Mask α} (c : choices P D x w)
    (top : ∀ y, choices P D x y → u y ≤ u w) (dear : u x < u w)
    (maximal : ∀ y, D y → ∃ z, D z ∧ ∀ t, D t → u t ≤ u z) :
    ∀ y, D y → u y ≤ u w := by
  intro y dy
  obtain ⟨z,dz,h⟩ := maximal w c.1
  exact Nat.le_trans (h y dy) (top z (lastChoice ok dz h (Nat.lt_of_lt_of_le dear (h w c.1))))

/-- A tested basis label before x is permanent, even if some other
member of the same group will lose. -/
theorem safe (xs : List α) (ord : order P xs) (full : ∀ z, z ∈ xs)
    (tr : ∀ a b c, P a b → P b c → P a c)
    (ib : ideal P B) (cov : FreeShore.covers M P B)
    (ok : valid P u) (f : front P B x)
    {D : Mask α} (s : support M B x D) (c : choices P D x w)
    (cheap : u w < u x) : win M u w := by
  let S := cut P B w
  let A : Mask α := fun z => u z < u w
  let T : Mask α := fun z => S z ∨ A z
  obtain ⟨ax,dx⟩ := pivot tr f s c
  have i : ideal P S := by
    intro a b ab hb
    exact ⟨ib _ _ ab hb.1,fun e => hb.2.2 (e ▸ ab),fun p => hb.2.2 (tr _ _ _ p ab)⟩
  have j : ideal P T := by
    intro a b ab hb
    exact hb.imp (i _ _ ab) (fun h => Nat.lt_trans (ok.2 _ _ ab) h)
  have tx : avail P T x :=
    ⟨fun h => h.elim ax.1 (Nat.lt_asymm cheap),fun z h => Or.inl (ax.2 z h)⟩
  have eq : ∀ y, edge M P x y → (S y ↔ T y) := by
    intro y e
    refine ⟨Or.inl, fun h => h.elim id (fun hy => ?_)⟩
    exact ⟨(cov x y e).resolve_left f.1,fun a => Nat.lt_irrefl _ (a ▸ hy),
      fun p => Nat.lt_asymm (ok.2 _ _ p) hy⟩
  have live := (local_decision (fun z h => Nat.lt_irrefl _ (ok.2 z z h))
    xs ord full x S T i ax j tx eq).mp dx.1
  have dep := M.diminish x (add w S) (add w T)
    (fun _ h => h.imp_right Or.inl)
  have mono := (M.step w (add x T)).1
  rw [show add w (add x T) = add x (add w T) by funext z; unfold add; grind] at mono
  apply Rank.smaller (B := T) (fun _ h => Or.inr h)
  have e : M.r (add x (add w S)) = M.r (add w S) := dx.2
  omega

/-- A nontrivial test either retires one victim or its whole group.
The first field counts comparisons, excluding the outside label. -/
structure Query where
  size : Nat
  positive : 0 < size
  outsideLast : Bool

def Query.retired (q : Query) := if q.outsideLast then q.size else 1
def Query.lossCost (q : Query) := if q.outsideLast then q.size else 0

theorem roundCharge (qs : List Query) :
    qs.length ≤ (qs.map Query.retired).sum ∧
    (qs.map Query.lossCost).sum ≤ (qs.map Query.retired).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have := q.positive
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    unfold Query.retired Query.lossCost at *
    split <;> omega

/-- Numerical trace of the nonempty rounds. Disjointness gives the
size bound. A round removes exactly the sum of its retirement counts. -/
inductive Schedule : Nat → List (List Query) → Prop where
  | done (m) : Schedule m []
  | next {m n qs rest} (active : 0 < List.length qs)
      (fit : (qs.map Query.size).sum ≤ m)
      (balance : n + (qs.map Query.retired).sum = m)
      (tail : Schedule n rest) : Schedule m (qs :: rest)

theorem charge {m : Nat} {rs : List (List Query)} (s : Schedule m rs) :
    rs.flatten.length ≤ m ∧ (rs.flatten.map Query.lossCost).sum ≤ m ∧
    (rs.flatten.map Query.size).sum + (List.range rs.length).sum ≤ m * rs.length := by
  induction s with
  | done => simp
  | @next m n qs rest active fit balance tail ih =>
    obtain ⟨a,b⟩ := roundCharge qs
    have h := Nat.mul_le_mul_right rest.length (show n+1 ≤ m by omega)
    rw [Nat.add_mul, Nat.one_mul] at h
    simp only [List.flatten_cons, List.length_append, List.map_append, List.sum_append,
      List.length_cons, List.range_succ, List.sum_cons, List.sum_nil, Nat.mul_succ]
    omega

end LinearMatroid.ShoreMaxima
