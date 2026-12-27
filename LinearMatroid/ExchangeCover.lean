import LinearMatroid.InversionMatch
import LinearMatroid.SwapComponents

/-! Charging missed winners to disjoint reversed possible exchanges. -/
namespace LinearMatroid.ExchangeCover
open InversionMatch SwapComponents
variable {α : Type} {M : Rank α} {p q : Order α} {R : α → α → Prop}

def respects (R : α → α → Prop) (p : Order α) :=
  ∀ a b, R a b → p.pos a < p.pos b

/-- A dot has a legal square even with every common comparison imposed. -/
theorem square (hp : respects R p) (hq : respects R q) {x y : α}
    (d : dot M p q x y) (ne : x ≠ y) :
    edge M R x y ∧ p.pos x < p.pos y ∧ q.pos y < q.pos x := by
  have a := direction (transpose d) ne.symm
  have b := direction d ne
  refine ⟨⟨ne,rect p q x (q.pos y),?_,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩,a,b⟩
  · intro i j h t
    exact t.imp (Nat.lt_trans (hp i j h)) (Nat.lt_trans (hq i j h))
  · unfold rect; omega
  · exact fun i h => Or.inl (hp i x h)
  · unfold rect; omega
  · exact fun i h => Or.inr (hq i y h)
  · unfold dot live at d
    rw [nextRect] at d
    omega

def crossing (M : Rank α) (R : α → α → Prop) (p q : Order α) (x y : α) :=
  win M p x ∧ ¬win M p y ∧ edge M R x y ∧ p.pos x < p.pos y ∧ q.pos y < q.pos x

/-- Match every missed winner to a distinct predicted winner. The latter
may still win in the true order. -/
theorem matching (hp : respects R p) (hq : respects R q) (ys : List α)
    (nd : ys.Nodup) (miss : ∀ y ∈ ys, win M q y ∧ ¬win M p y) :
    ∃ ps : List (α × α), ps.map Prod.snd = ys ∧ (ps.map Prod.fst).Nodup ∧
      ∀ e ∈ ps, dot M p q e.1 e.2 ∧ crossing M R p q e.1 e.2 := by
  induction ys with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | cons y ys ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨ps,eq,dist,good⟩ := ih tail (fun z h => miss z (by simp [h]))
    obtain ⟨yes,no⟩ := miss y (by simp)
    obtain ⟨x,h⟩ := existsDot yes p
    have d := transpose h
    have w := source d
    have ne : x ≠ y := fun t => no (t ▸ w)
    refine ⟨(x,y)::ps,by simp [eq],List.nodup_cons.mpr ⟨?_,dist⟩,?_⟩
    · intro mem
      obtain ⟨⟨z,t⟩,hz,rfl⟩ := List.mem_map.mp mem
      have u : y = t := unique d (good _ hz).1
      apply fresh
      rw [← eq,u]
      exact List.mem_map_of_mem hz
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨d,w,no,square hp hq d ne⟩
      · exact good e he

private theorem charge (c : α → Nat) (xs ground : List α) (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ground) : (xs.map c).sum ≤ (ground.map c).sum := by
  induction xs generalizing ground with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp (sub x (by simp))
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have h := ih (a++b) tail (by
      intro y hy
      have u := sub y (by simp [hy])
      have ne : y ≠ x := fun e => fresh (e ▸ hy)
      simpa [ne] using u)
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at *
    omega

/-- Scaled fractional payments need only cover reversed edges across
the prediction, and only those still tied after the public grouping. -/
theorem budget {β : Type} (cell : α → β)
    (agree : ∀ x y, p.pos x < p.pos y → q.pos y < q.pos x → cell x = cell y)
    (hp : respects R p) (hq : respects R q) (ys : List α)
    (nd : ys.Nodup) (miss : ∀ y ∈ ys, win M q y ∧ ¬win M p y)
    (ground : List α) (full : ∀ x, x ∈ ground) (c : α → Nat) (unit : Nat)
    (pay : ∀ x y, cell x = cell y → crossing M R p q x y → unit ≤ c x + c y) :
    unit * ys.length ≤ (ground.map c).sum := by
  obtain ⟨ps,eq,dist,good⟩ := matching hp hq ys nd miss
  have dis : (ps.map Prod.fst ++ ps.map Prod.snd).Nodup := by
    refine List.nodup_append.mpr ⟨dist,eq.symm ▸ nd,?_⟩
    intro x hx y hy e
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    exact (good b hb).2.2.1 (e ▸ (good a ha).2.1)
  apply Nat.le_trans _ (charge c _ ground dis (fun x _ => full x))
  rw [← eq,List.map_append,List.sum_append]
  clear eq nd miss dis dist
  induction ps with
  | nil => simp
  | cons a ps ih =>
    have h := ih (fun b hb => good b (by simp [hb]))
    have t := (good a (by simp)).2
    have u := pay _ _ (agree _ _ t.2.2.2.1 t.2.2.2.2) t
    simp only [List.map_cons,List.length_cons,List.sum_cons,Nat.mul_succ] at *
    omega

end LinearMatroid.ExchangeCover
