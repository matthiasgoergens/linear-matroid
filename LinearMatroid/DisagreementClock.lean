import LinearMatroid.ExchangeSaturation

/-! Charging shared comparison probes and bounding changes of winner counts
across a separator of the possible exchange graph. -/
namespace LinearMatroid.DisagreementClock
open Classical InversionMatch ExchangeCover
noncomputable section
variable {α : Type} {M : Rank α} {p q : Order α} {R : α → α → Prop}

def bit (f : Mask α) (x : α) := decide (f x)

def count (xs : List α) (f : Mask α) := (xs.filter (bit f)).length

/-- At most k disjoint possible exchanges can leave A. -/
def boundary (M : Rank α) (R : α → α → Prop) (A : Mask α) (k : Nat) :=
  ∀ es : List (α × α), (es.map Prod.fst).Nodup → (es.map Prod.snd).Nodup →
    (∀ e ∈ es, A e.1 ∧ ¬A e.2 ∧ SwapComponents.edge M R e.1 e.2) → es.length ≤ k

theorem move (hp : respects R p) (hq : respects R q) (xs : List α)
    (nd : xs.Nodup) (full : ∀ x, x ∈ xs) (A : Mask α) (k : Nat)
    (small : boundary M R A k) :
    count xs (fun x => A x ∧ win M p x) ≤ count xs (fun x => A x ∧ win M q x) + k := by
  let L := xs.filter (bit fun x => A x ∧ win M p x)
  have ex (x : α) : ∃ y, win M p x → dot M p q x y := by
    by_cases w : win M p x
    · obtain ⟨y,d⟩ := existsDot w q
      exact ⟨y,fun _ => d⟩
    · exact ⟨x,fun h => False.elim (w h)⟩
  let f := fun x => (ex x).choose
  have good (x : α) (h : x ∈ L) : A x ∧ dot M p q x (f x) := by
    have a : A x ∧ win M p x := by simpa only [bit,decide_eq_true_eq] using (List.mem_filter.mp h).2
    exact ⟨a.1,(ex x).choose_spec a.2⟩
  have n : L.Nodup := nd.sublist List.filter_sublist
  have n' : (L.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ n
    intro x y hx hy ne eq
    apply ne
    have a := (good x hx).2
    rw [eq] at a
    exact InversionMatch.unique (transpose a) (transpose (good y hy).2)
  let inside := fun x => decide (A (f x))
  let U := L.filter inside
  let V := L.filter (fun x => !inside x)
  have a : U.length ≤ count xs (fun x => A x ∧ win M q x) := by
    have nu : (U.map f).Nodup := n'.sublist (List.Sublist.map _ List.filter_sublist)
    rw [← List.length_map (f := f)]
    apply nu.length_le_of_subset
    intro y hy
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp hy
    obtain ⟨l,i⟩ := List.mem_filter.mp h
    refine List.mem_filter.mpr ⟨full _,?_⟩
    simp only [bit,decide_eq_true_eq]
    exact ⟨of_decide_eq_true i,source (transpose (good x l).2)⟩
  have b : V.length ≤ k := by
    let es := V.map fun x => (x,f x)
    have s : es.length ≤ k := by
      apply small
      · simpa [es,Function.comp_def] using (show V.Nodup from n.sublist List.filter_sublist)
      · simpa [es,Function.comp_def] using
          (show (V.map f).Nodup from n'.sublist (List.Sublist.map _ List.filter_sublist))
      · intro e he
        obtain ⟨x,h,rfl⟩ := List.mem_map.mp he
        obtain ⟨l,i⟩ := List.mem_filter.mp h
        have out : ¬A (f x) := by simpa [inside] using i
        have g := good x l
        exact ⟨g.1,out,(square hp hq g.2 (by intro e; exact out (e ▸ g.1))).1⟩
    simpa [es] using s
  have len : U.length + V.length = L.length := by
    simpa [U,V] using (List.filter_append_perm inside L).length_eq
  change L.length ≤ _
  omega

/-- Sum over any subfamily of live bins, using the true majority bit
per bin (or any fixed reference bit). The two unions cost k each. -/
theorem drift {rate p0 p1 q0 q1 n1 err k : Nat}
    (falsePos : p0 ≤ q0+k) (lost : q1 ≤ p1+k) (within : p1 ≤ n1)
    (estimate : rate ≤ p0 + (n1-p1)) (noise : q0 + (n1-q1) ≤ err) :
    rate ≤ err + 2*k := by omega

/-- Probe requests run for rational time, scaled by a common denominator.
paid is the rate of requests still in their benchmark prefixes. -/
theorem clock (ticks : List (Nat × Nat × Nat)) (floorRate cap : Nat)
    (step : ∀ t ∈ ticks, floorRate ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 + cap) :
    (ticks.map Prod.fst).sum * floorRate ≤ (ticks.map fun t => t.1*t.2.1).sum ∧
    (ticks.map fun t => t.1*t.2.1).sum ≤ (ticks.map fun t => t.1*t.2.2).sum +
      (ticks.map Prod.fst).sum * cap := by
  induction ticks with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨a,b⟩ := step t (by simp)
    specialize ih (fun x h => step x (by simp [h]))
    have l := Nat.mul_le_mul_left t.1 a
    have u := Nat.mul_le_mul_left t.1 b
    rw [Nat.mul_add] at u
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    omega

end
end LinearMatroid.DisagreementClock

namespace LinearMatroid.DisagreementClock
open InversionMatch ExchangeCover
variable {α : Type} {M : Rank α} {p q : Order α} {R : α → α → Prop}

/-- Every matching leaving a union of current bins spends distinct
separator labels, even when a pair has two choices. -/
theorem hit (P : Mask α) (S : List α) (es : List (α × α))
    (l : (es.map Prod.fst).Nodup) (r : (es.map Prod.snd).Nodup)
    (good : ∀ e ∈ es, P e.1 ∧ ¬P e.2 ∧ (e.1 ∈ S ∨ e.2 ∈ S)) :
    es.length ≤ S.length := by
  classical
  let pick := fun e : α × α => if e.1 ∈ S then e.1 else e.2
  have nd : (es.map pick).Nodup := by
    apply List.pairwise_map.mpr
    have a := List.pairwise_map.mp l
    have b := List.pairwise_map.mp r
    have both : es.Pairwise (fun x y => x.1 ≠ y.1 ∧ x.2 ≠ y.2) :=
      List.pairwise_and_iff.mpr ⟨a,b⟩
    apply List.Pairwise.imp_of_mem _ both
    intro x y hx hy h
    have := good x hx
    have := good y hy
    unfold pick
    grind
  rw [← List.length_map (f := pick)]
  apply nd.length_le_of_subset
  intro x hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  obtain ⟨a,b,c⟩ := good e he
  unfold pick
  grind

theorem cutBound (P : Mask α) (S : List α)
    (cut : ∀ x y, P x → ¬ P y → SwapComponents.edge M R x y → x ∈ S ∨ y ∈ S) :
    boundary M R P S.length := by
  classical
  intro es l r good
  apply hit P S es l r
  intro e h
  obtain ⟨a,b,c⟩ := good e h
  exact ⟨a,b,cut _ _ a b c⟩

open ExchangeSaturation

/-- On either side, errors on ready labels inject into the common
exception set. Only reversed possible exchanges at a ready endpoint
need coverage. p is the actual order. -/
theorem ready (hp : respects R p) (hq : respects R q) (U : Mask α) (S xs : List α)
    (cover : ∀ x y, crossing M R p q x y → U x ∨ U y → x ∈ S ∨ y ∈ S)
    (nd : xs.Nodup) (side : (∀ x ∈ xs, U x ∧ ExchangeSaturation.extra M p q x) ∨
      (∀ x ∈ xs, U x ∧ ExchangeSaturation.extra M q p x)) : xs.length ≤ S.length := by
  classical
  have aux (f g : α → α)
      (valid : ∀ x ∈ xs, pair M p q (f x) (g x) ∧ (U (f x) ∨ U (g x)))
      (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → g x = g y → x = y) :
      xs.length ≤ S.length := by
    let es := xs.map fun x => (f x,g x)
    have h : es.length ≤ S.length := by
      apply hit (win M p) S
      · simp only [es,List.map_map]
        apply List.pairwise_map.mpr
        apply List.Pairwise.imp_of_mem _ nd
        intro x y hx hy ne eq
        change f x = f y at eq
        have t := (valid x hx).1
        rw [eq] at t
        exact ne (inj x hx y hy eq (row t (valid y hy).1))
      · simp only [es,List.map_map]
        apply List.pairwise_map.mpr
        apply List.Pairwise.imp_of_mem _ nd
        intro x y hx hy ne eq
        change g x = g y at eq
        have t := (valid x hx).1
        rw [eq] at t
        exact ne (inj x hx y hy (column t (valid y hy).1) eq)
      · intro e he
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
        have c := (sound hp hq (valid x hx).1).1
        exact ⟨c.1,c.2.1,cover _ _ c (valid x hx).2⟩
    simpa [es] using h
  rcases side with l|r
  · have ex (x : α) : ∃ y, x ∈ xs → pair M p q x y := by
      by_cases h : x ∈ xs
      · obtain ⟨y,a⟩ := left (l x h).2
        exact ⟨y,fun _ => a⟩
      · exact ⟨x,fun t => False.elim (h t)⟩
    exact aux id (fun x => (ex x).choose)
      (fun x h => ⟨(ex x).choose_spec h,.inl (l x h).1⟩) (fun _ _ _ _ e _ => e)
  · have ex (y : α) : ∃ x, y ∈ xs → pair M p q x y := by
      by_cases h : y ∈ xs
      · obtain ⟨x,a⟩ := right (r y h).2
        exact ⟨x,fun _ => a⟩
      · exact ⟨y,fun t => False.elim (h t)⟩
    exact aux (fun y => (ex y).choose) id
      (fun y h => ⟨(ex y).choose_spec h,.inr (r y h).1⟩) (fun _ _ _ _ _ e => e)

/-- Even when many labels pay into one account, only its total matters. -/
theorem shared {β : Type} [DecidableEq β] (bench charges : List β) (scale : Nat)
    (sub : charges ⊆ bench) (budget : ∀ x ∈ bench, charges.count x ≤ scale) :
    charges.length ≤ scale * bench.length := by
  induction bench generalizing charges with
  | nil =>
    have h : charges = [] := by
      cases charges with
      | nil => rfl
      | cons a l => exact False.elim (by simpa using sub (show a ∈ a :: l by simp))
    simp [h]
  | cons a l ih =>
    let rest := charges.filter (fun x => !(x == a))
    have s : rest ⊆ l := by
      intro x hx
      obtain ⟨m,n⟩ := List.mem_filter.mp hx
      have := sub m
      simp at n
      exact (List.mem_cons.mp this).resolve_left n
    have b := ih rest s (fun x hx => Nat.le_trans (List.Sublist.count_le x List.filter_sublist)
      (budget x (by simp [hx])))
    have t := budget a (by simp)
    have len : charges.count a + rest.length = charges.length := by
      rw [List.count_eq_length_filter]
      simpa [rest] using (List.filter_append_perm (fun x => x == a) charges).length_eq
    rw [List.length_cons,Nat.mul_succ]
    omega

/-- Transcript bound. The list records one entry per scaled unit of
pending service. A completed comparison consumes scale units. -/
theorem portfolio {β : Type} [DecidableEq β] (bench charges : List β)
    (ticks : List (Nat × Nat × Nat)) (scale T d cap queries : Nat)
    (pos : 0 < scale) (duration : (ticks.map Prod.fst).sum = scale*T)
    (step : ∀ t ∈ ticks, d ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 + cap)
    (meter : (ticks.map fun t => t.1*t.2.2).sum = charges.length)
    (cost : scale * queries ≤ (ticks.map fun t => t.1*t.2.1).sum)
    (sub : charges ⊆ bench) (budget : ∀ x ∈ bench, charges.count x ≤ scale) :
    max queries (T*d) ≤ bench.length + T*cap := by
  obtain ⟨a,b⟩ := clock ticks d cap step
  rw [duration,Nat.mul_assoc] at a
  rw [meter,duration,Nat.mul_assoc] at b
  have c := shared bench charges scale sub budget
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_add]
  rcases Nat.le_total queries (T*d) with h|h
  · rw [Nat.max_eq_right h]; omega
  · rw [Nat.max_eq_left h]; omega

end LinearMatroid.DisagreementClock
