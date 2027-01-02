import LinearMatroid.HallSwitch

/-! Process the second order backwards. The later choices are retained
as a set of first winners. A local scan can choose a new winner even
when this retained set does not respect the public order. -/
namespace LinearMatroid.HallReverse
open InversionMatch SwapComponents ExchangeCover DirectExchange
variable {α : Type} {M : Rank α} {p : Order α} {G K : Mask α}
    {A R : α → α → Prop} {x y : α}

def ctx (p : Order α) (K : Mask α) (x : α) := scan K p (p.pos x)

structure Pivot (M : Rank α) (p : Order α) (G : Mask α) (A : α → α → Prop)
    (K : Mask α) (x y : α) : Prop where
  old : win M p x
  fresh : ¬ K y
  newWin : G y
  fixed : G x → y = x
  forward : y ≠ x → A y x ∧ p.pos x < p.pos y
  gain : raises M y (ctx p K x)
  exchange : ∀ R, respects R p → (∀ r, respects A r → respects R r) →
    ideal R K → y ≠ x → edge M R y x

theorem choose (q : Order α) (hq : respects A q)
    (tr : ∀ i j k, A i j → A j k → A i k)
    (fixed : ∀ r, respects A r → ∀ i, win M r i ↔ G i)
    (old : win M p x) (start : raises M x (ctx p K x)) :
    ∃ y, Pivot M p G A K x y := by
  let J := ctx p K x
  have fresh (i : α) (h : raises M i J) : ¬ J i := by
    intro hi
    have eq : add i J = J := by funext u; unfold add; grind
    exact Nat.lt_irrefl _ (show M.r J < M.r J by unfold raises at h; rwa [eq] at h)
  by_cases g : G x
  · exact ⟨x,old,fun k => fresh x start (Or.inl k),g,fun _ => rfl,
      fun e => False.elim (e rfl),start,fun _ _ _ _ e => False.elim (e rfl)⟩
  obtain ⟨r,hr,early⟩ := HallSwitch.first hq tr x
  have dead : ¬ raises M x (scan J r (r.pos x)) :=
    fun h => g ((fixed r hr x).mp (Rank.smaller (fun _ e => Or.inr e) h))
  obtain ⟨z,lt,w,l⟩ := blocker start _ dead
  let D := scan J r (r.pos z)
  have comm : add z (add x D) = add x (add z D) := by funext i; unfold add; grind
  change M.r D < M.r (add x D) at w
  change ¬ M.r (add z D) < M.r (add x (add z D)) at l
  have step := M.step z (add x D)
  rw [comm] at step
  have wz : M.r D < M.r (add z D) := by omega
  have gz := (fixed r hr z).mp (Rank.smaller (fun _ h => Or.inr h) wz)
  have gain : raises M z J := Rank.smaller (fun _ h => Or.inl h) wz
  have nz := fresh _ gain
  have xz : p.pos x < p.pos z := by
    have n : ¬ p.pos z < p.pos x := fun h => nz (Or.inr h)
    have ne : p.pos z ≠ p.pos x := fun e => Nat.lt_irrefl _ (p.inj e ▸ lt)
    omega
  refine ⟨z,old,fun k => nz (Or.inl k),gz,fun e => False.elim (g e),
    fun _ => ⟨early _ lt,xz⟩,gain,?_⟩
  intro R hp sub legal ne
  have h := sub r hr
  refine ⟨ne,D,?_,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro i j e t
    exact t.imp (fun u => u.imp (legal _ _ e) (Nat.lt_trans (hp _ _ e)))
      (Nat.lt_trans (h _ _ e))
  · exact fun t => t.elim nz (Nat.lt_irrefl _)
  · exact fun i e => Or.inr (h _ _ e)
  · exact fun t => t.elim (fresh x start) (Nat.lt_asymm lt)
  · exact fun i e => Or.inl (Or.inr (hp _ _ e))
  · rw [comm]; omega

/-- All remaining second winners retain their gains. -/
def intact (M : Rank α) (p : Order α) (K : Mask α) (j : Nat) :=
  ∀ z, p.pos z < j → win M p z → raises M z (ctx p K z)

theorem preserve (pv : Pivot M p G A K x y) (h : intact M p K (p.pos x+1)) :
    intact M p (add y K) (p.pos x) := by
  intro z lt wz
  let J := ctx p K z
  have a : raises M z J := h z (by omega) wz
  have b : raises M y (add z J) := by
    refine Rank.smaller ?_ pv.gain
    rintro i (rfl|k|k)
    · exact Or.inr lt
    · exact Or.inl k
    · exact Or.inr (Nat.lt_trans k lt)
  have eq : ctx p (add y K) z = add y J := by
    funext i; unfold J ctx scan add; grind
  rw [eq]
  have comm : add y (add z J) = add z (add y J) := by funext i; unfold add; grind
  have := M.step y J
  unfold raises at *
  rw [comm] at b
  omega

inductive Run (M : Rank α) (p : Order α) (G : Mask α) (A : α → α → Prop) :
    Mask α → Nat → Prop where
  | done (K : Mask α) : Run M p G A K 0
  | skip {K : Mask α} {j : Nat} : (∀ x, p.pos x = j → ¬ win M p x) →
      Run M p G A K j → Run M p G A K (j+1)
  | take {K : Mask α} {x y : α} : Pivot M p G A K x y →
      Run M p G A (add y K) (p.pos x) → Run M p G A K (p.pos x+1)

theorem reverseRun (q : Order α) (hq : respects A q)
    (tr : ∀ i j k, A i j → A j k → A i k)
    (fixed : ∀ r, respects A r → ∀ i, win M r i ↔ G i) (p : Order α) :
    Run M p G A (fun _ => False) p.size := by
  suffices ∀ j K, intact M p K j → Run M p G A K j from
    this _ _ (fun z _ w => Rank.smaller (fun _ h => h.elim False.elim id) w)
  intro j
  induction j with
  | zero => exact fun _ _ => .done _
  | succ j ih =>
    intro K h
    by_cases e : ∃ x, p.pos x = j ∧ win M p x
    · obtain ⟨x,rfl,w⟩ := e
      obtain ⟨y,pv⟩ := choose q hq tr fixed w (h x (by omega) w)
      exact .take pv (ih _ (preserve pv h))
    · exact .skip (fun x eq w => e ⟨x,eq,w⟩)
        (ih K (fun z lt w => h z (by omega) w))

end LinearMatroid.HallReverse
