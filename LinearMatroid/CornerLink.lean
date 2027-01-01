import LinearMatroid.PolarRepair
import LinearMatroid.Posterior

/-! Three-corner reconstruction and the minimum separating connectivity. -/
namespace LinearMatroid.CornerLink
open Classical LocalOrder Freeze Nomination Noisy SharedPadding BatchSpill PolarRepair
noncomputable section
variable {α : Type}

theorem locate (M : Rank α) (C D U : Mask α) (left : Sub C U)
    (right : ∀ x, D x → ¬U x) (xs : List α) (full : ∀ x, x ∈ xs) :
    absorbed M C D xs + M.r allItems ≤ M.r U + M.r (outside U) := by
  let A : Mask α := fun x => U x ∧ ¬ C x
  have count (ys : List α) : absorbed M C D ys + tally (pick M C (outside C)) ys ≤
      tally (pick M C A) ys + tally (takeItem M (outside U)) ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have a (h : pick M C (outside C) x t) (u : U x) : pick M C A x t :=
        ⟨⟨u,h.1⟩, Rank.smaller (fun _ p => p.imp_right (fun z => ⟨z.1,z.2.2⟩)) h.2⟩
      have b (h : pick M C (outside C) x t) (u : ¬U x) : takeItem M (outside U) x t := by
        refine ⟨u, Rank.smaller ?_ h.2⟩
        exact fun y z => Or.inr ⟨z.1,fun c => z.2 (left y c)⟩
      have c (h : rest M C D x t) (u : U x) : pick M C A x t := by
        refine ⟨⟨u,h.1.1⟩, Rank.smaller ?_ h.2⟩
        exact fun y p => p.imp_right (fun z => ⟨z.1,z.2.2,fun d => right y d z.2.1⟩)
      have d (h : truth M x t) (u : ¬U x) : takeItem M (outside U) x t :=
        restrict_take (fun _ _ => trivial) u h
      have := right x
      simp only [absorbed,tally] at *
      grind
  have a := total M C (outside C) xs
  rw [pool_full C xs full] at a
  have b := total M C A xs
  rw [show pool C A xs = U by funext y; simp [pool,seen,full,A]; have := left y; grind] at b
  have c := greedy_rank M (outside U) xs
  rw [show seen (outside U) xs = outside U by funext y; simp [seen,full]] at c
  have := count xs
  omega

theorem upper (M : Rank α) (C D U : Mask α) (left : Sub C U)
    (right : ∀ x, D x → ¬U x) (xs : List α) (full : ∀ x, x ∈ xs) :
    misses M C D xs + 2*M.r allItems ≤ 2*(M.r U + M.r (outside U)) := by
  have apart : ∀ x, C x → ¬D x := fun x c d => right x d (left x c)
  have := exactBill M C D apart xs full
  have := reconstruction M C D apart xs full
  have := locate M C D U left right xs full
  omega

/-- P is already contracted and E is the remaining support including P.
Allow overlap in the covering sets. -/
def Bound (M : Rank α) (C D P E : Mask α) (k : Nat) :=
  ∀ X Y : Mask α, Sub C X → Sub D Y → Sub P X → Sub P Y →
    (∀ x, E x → X x ∨ Y x) → k + M.r E + M.r P ≤ M.r X + M.r Y

theorem preserve (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (C D P E : Mask α) (k : Nat) (h : Bound M C D P E k) (e : α) (mem : E e) :
    Bound M C D P (fun x => E x ∧ x ≠ e) k ∨ Bound M C D (add e P) E k := by
  by_cases ok : Bound M C D P (fun x => E x ∧ x ≠ e) k
  · exact .inl ok
  right
  unfold Bound at ok
  simp only [not_forall] at ok
  obtain ⟨A,B,a,b,p,q,cover,bad⟩ := ok
  intro X Y c d u v both
  have one := h (join A X) (fun x => B x ∧ Y x)
    (fun x t => Or.inl (a x t)) (fun x t => ⟨b x t,d x t⟩)
    (fun x t => Or.inl (p x t)) (fun x t => ⟨q x t,v x (Or.inr t)⟩)
    (by intro x t; by_cases f : x = e
        · exact Or.inl (Or.inr (u x (Or.inl f)))
        have := cover x ⟨t,f⟩
        have := both x t
        unfold join; grind)
  have two := h (fun x => A x ∧ X x) (join B Y)
    (fun x t => ⟨a x t,c x t⟩) (fun x t => Or.inl (b x t))
    (fun x t => ⟨p x t,u x (Or.inr t)⟩) (fun x t => Or.inl (q x t))
    (by intro x t; by_cases f : x = e
        · exact Or.inr (Or.inr (v x (Or.inl f)))
        have := cover x ⟨t,f⟩
        have := both x t
        unfold join; grind)
  have := Posterior.rankSubmod M xs full A X
  have := Posterior.rankSubmod M xs full B Y
  have step := M.step e (fun x => E x ∧ x ≠ e)
  rw [show add e (fun x => E x ∧ x ≠ e) = E by funext x; simp only [add]; grind] at step
  have := M.step e P
  omega

theorem link (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (C D : Mask α) (k : Nat) (apart : ∀ x, C x → ¬D x)
    (cut : ∀ U : Mask α, Sub C U → Sub D (outside U) →
      k + M.r allItems ≤ M.r U + M.r (outside U)) :
    ∃ P : Mask α, (∀ x, P x → ¬C x ∧ ¬D x) ∧
      k + M.r (join C (join D P)) + M.r P ≤ M.r (join C P) + M.r (join D P) := by
  have mono (A B : Mask α) (sub : Sub A B) : M.r A ≤ M.r B := by
    have t := total M A B xs
    rw [show pool A B xs = B by funext x; simp [pool,seen,full]; have := sub x; grind] at t
    omega
  have start : Bound M C D (fun _ => False) allItems k := by
    intro X Y c d _ _ both
    let U : Mask α := fun x => X x ∧ ¬ D x
    have := cut U (fun x h => ⟨c x h,apart x h⟩) (fun _ h t => t.2 h)
    have := mono U X (fun _ h => h.1)
    have := mono (outside U) Y (by
      intro x h
      rcases both x trivial with e|e
      · exact d x (by apply Classical.byContradiction; intro n; exact h ⟨e,n⟩)
      · exact e)
    rw [M.zero]
    omega
  suffices aux : ∀ (ys : List α) (P E : Mask α), Bound M C D P E k →
      (∀ x, P x → ¬C x ∧ ¬D x) → (∀ x, C x ∨ D x ∨ P x → E x) →
      (∀ x, E x → C x ∨ D x ∨ P x ∨ x ∈ ys) →
      ∃ W : Mask α, (∀ x, W x → ¬C x ∧ ¬D x) ∧
        k + M.r (join C (join D W)) + M.r W ≤ M.r (join C W) + M.r (join D W) from
    aux xs _ _ start (by simp) (fun _ _ => trivial) (fun x _ => by simp [full])
  intro ys
  induction ys with
  | nil =>
    intro P E h dis inc cover
    have eq : join C (join D P) = E := by
      funext x
      have := cover x
      have := inc x
      simp only [join]; grind
    refine ⟨P,dis,?_⟩
    rw [eq]
    apply h _ _ (fun _ a => .inl a) (fun _ a => .inl a) (fun _ a => .inr a) (fun _ a => .inr a)
    intro x hx
    have := cover x hx
    simp only [join]; grind
  | cons e ys ih =>
    intro P E h dis inc cover
    by_cases extra : E e ∧ ¬(C e ∨ D e ∨ P e)
    · rcases preserve M xs full C D P E k h e extra.1 with del|con
      · apply ih _ _ del dis
        · intro x hx; exact ⟨inc x hx,by grind⟩
        · intro x hx; have := cover x hx.1; grind
      · apply ih _ _ con
        · intro x hx; rcases hx with rfl|hx
          · grind
          · exact dis x hx
        · intro x hx
          unfold add at hx
          have := inc x
          grind
        · intro x hx; have := cover x hx; unfold add; grind
    · apply ih _ _ h dis inc
      intro x hx; have := cover x hx; grind

theorem lower (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (C D : Mask α) (k : Nat) (apart : ∀ x, C x → ¬D x)
    (cut : ∀ U : Mask α, Sub C U → Sub D (outside U) →
      k + M.r allItems ≤ M.r U + M.r (outside U)) :
    ∃ ys, ys.Perm xs ∧ 2*k ≤ misses M C D ys := by
  obtain ⟨P,dis,h⟩ := link M xs full C D k apart cut
  let p := fun x => decide (P x)
  let d := fun x => decide (D x)
  let ps := xs.filter p
  let rem := xs.filter (fun x => !p x)
  let ds := rem.filter d
  let tail := rem.filter (fun x => !d x)
  let ys := tail ++ (ds ++ ps)
  have perm : ys.Perm xs := by
    rw [show ys = (tail ++ ds) ++ ps by simp [ys]]
    exact ((List.Perm.append_right ps
      ((List.perm_append_comm.trans (List.filter_append_perm d rem)) :
        (tail ++ ds).Perm rem))).trans
      (List.perm_append_comm.trans (List.filter_append_perm p xs))
  have fy : ∀ x, x ∈ ys := fun x => perm.mem_iff.mpr (full x)
  have pm (x : α) : x ∈ ps ↔ P x := by simp [ps,p,full]
  have dm (x : α) : x ∈ ds ↔ D x := by
    have := dis x
    simp [ds,rem,p,d,full]; grind
  have cnt (zs : List α) (ok : ∀ x ∈ zs, D x) :
      tally (truth M) (zs ++ ps) + tally (pick M C (outside C)) ps ≤
      absorbed M C D (zs ++ ps) + tally (truth M) ps +
        tally (pick M C (outside C)) (zs ++ ps) := by
    induction zs with
    | nil => simp only [List.nil_append]; omega
    | cons x zs ih =>
      have := ok x (by simp)
      specialize ih (fun y hy => ok y (by simp [hy]))
      simp only [List.cons_append,absorbed,tally] at *
      grind
  have hi := cnt ds (fun x m => (dm x).mp m)
  have grow (l : List α) : absorbed M C D (ds ++ ps) ≤ absorbed M C D (l ++ (ds ++ ps)) := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons x l ih => simp only [List.cons_append,absorbed,tally] at *; omega
  have gg := grow tail
  change _ ≤ absorbed M C D ys at gg
  have one := greedy_rank M allItems ps
  have two := greedy_rank M allItems (ds ++ ps)
  have three := total M C (outside C) ps
  have four := total M C (outside C) (ds ++ ps)
  rw [show seen allItems ps = P by funext x; simp [seen,pm,allItems]] at one
  rw [show seen allItems (ds ++ ps) = join D P by
      funext x; simp [seen,pm,dm,allItems,join]] at two
  rw [show pool C (outside C) ps = join C P by
      funext x; simp [pool,seen,pm,outside,join]; grind] at three
  rw [show pool C (outside C) (ds ++ ps) = join C (join D P) by
      funext x; simp [pool,seen,pm,dm,outside,join]; grind] at four
  have := exactBill M C D apart ys fy
  have := reconstruction M C D apart ys fy
  unfold truth at hi
  exact ⟨ys,perm,by omega⟩

end
end LinearMatroid.CornerLink
