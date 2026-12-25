import LinearMatroid.MaskedTranscript

namespace LinearMatroid.ContactForest
variable {α : Type}

/-- The two endpoint lists record degrees on the two sides of the
exchange bipartition. The edge gaps telescope into signed degrees. -/
def weight (p : α → Int) (es : List (α × α)) : Int :=
  (es.map (fun e => p e.2 - p e.1)).sum

theorem signed (p : α → Int) (es : List (α × α)) :
    weight p es = ((es.map Prod.snd).map p).sum - ((es.map Prod.fst).map p).sum := by
  unfold weight
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem permSum {a b : List Int} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons | swap | trans => (try simp only [List.sum_cons] at *) <;> omega

theorem decode (p : α → Int) (tie : List (α × α) → Nat)
    (feasible : List (α × α) → Prop) (a b : List (α × α))
    (hb : feasible b)
    (chosen : ∀ c, feasible c → weight p c = weight p a → c ≠ a → tie a < tie c)
    (first : tie b ≤ tie a)
    (left : (b.map Prod.fst).Perm (a.map Prod.fst))
    (right : (b.map Prod.snd).Perm (a.map Prod.snd)) : b = a := by
  have h : weight p b = weight p a := by
    rw [signed,signed,permSum (left.map p),permSum (right.map p)]
  exact Classical.byContradiction fun ne => (Nat.not_lt.mpr first) (chosen b hb h ne)

/-- A tie-broken nearest site stays nearest along its geodesic. -/
theorem geodesic (a b c d e : Nat) (best : b+c < d ∨ (b+c = d ∧ a ≤ e))
    (f : Nat) (triangle : d ≤ b+f) : c < f ∨ (c = f ∧ a ≤ e) := by omega

/-- Two adjacent vertices of the site-to-site path. The first is
at distance a from its start and the second b from its end. -/
theorem boundary (a b edge u v length crossing : Nat)
    (path : a+edge+b = length) (ownerLeft : u ≤ a) (ownerRight : v ≤ b)
    (tri : crossing ≤ u+edge+v) : crossing ≤ 2*length := by omega

/-- Both owners can use the same starting site as competitor.
Even a path ending outside the mask gives a short contact. -/
theorem radial (a edge u v R gap : Nat)
    (path : a+edge ≤ R) (left : u ≤ a) (right : v ≤ a+edge)
    (tri : gap ≤ u+edge+v) : gap ≤ 2*R := by omega

def chain (step : α → α → Prop) : α → List α → Prop
  | _, [] => True
  | x, y::ys => step x y ∧ chain step y ys

/-- If all short adjacent contacts starting in a packet stay
inside, every point of a path through those contacts stays inside. -/
theorem stays (P : α → Prop) (step : α → α → Prop) (x : α) (xs : List α)
    (start : P x) (path : chain step x xs)
    (closed : ∀ a b, P a → step a b → P b) : ∀ y ∈ x::xs, P y := by
  induction xs generalizing x with
  | nil => simpa using start
  | cons z zs ih =>
    rw [chain] at path
    have rest := ih z (closed x z start path.1) path.2
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact start
    · exact rest y h

/-- A common point of two balls of radius R puts the packets
within a projected contact of length at most 4R. -/
theorem disjoint (R d gap : Nat) (contact : gap ≤ 2*d)
    (isolated : 4*R < gap) (common : d ≤ R+R) : False := by omega

/-- Disjoint lists of r vertices, one per exceptional packet. -/
theorem pack (balls : List (List α)) (r n : Nat)
    (size : ∀ l ∈ balls, r ≤ l.length)
    (space : (balls.flatMap id).length ≤ n) : balls.length*r ≤ n := by
  induction balls generalizing n with
  | nil => simp
  | cons l ls ih =>
    have h := size l (by simp)
    simp only [List.flatMap_cons,id_eq,List.length_append] at space
    have e := ih (n-l.length) (fun b hb => size b (by simp [hb])) (by omega)
    rw [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- When r=q² and every exceptional packet has at most q labels,
there are at most n/q exceptional answers at this depth. -/
theorem answers (q n num count : Nat)
    (bound : num*(q*q) ≤ n) (size : count ≤ num*q) : count*q ≤ n := by
  rw [← Nat.mul_assoc] at bound
  exact Nat.le_trans (Nat.mul_le_mul_right q size) bound

end LinearMatroid.ContactForest
