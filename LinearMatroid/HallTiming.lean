import LinearMatroid.HallSwitch

/-! Thresholds at two available winners. -/
namespace LinearMatroid.HallTiming
open InversionMatch DirectExchange HallSwitch
variable {α : Type} {M : Rank α} {p : Order α} {x y t u : α} {K I : Mask α}

def base (p : Order α) (x : α) (K : Mask α) : Mask α :=
  fun i => p.pos i < p.pos x ∨ K i

theorem rev (h : flipAt M p x K t) : flipAt M p x K t ∧
    raises M t (base p x K) ∧ ¬ raises M t (add x (base p x K)) := by
  refine ⟨h,?_⟩
  let J := base p x K
  have c : add t (add x J) = add x (add t J) := by funext i; unfold add; grind
  have := M.step t (add x J)
  have := M.step t J
  change M.r J < M.r (add x J) ∧ ¬ M.r (add t J) < M.r (add x (add t J)) at h
  change M.r J < M.r (add t J) ∧ ¬ M.r (add x J) < M.r (add t (add x J))
  rw [c]; rw [c] at *
  omega

theorem threshold (h : raises M t K) (p : Order α) : ∃ w, flipAt M p w K t := by
  have stop : ¬ raises M t (scan K p p.size) := by
    have eq : add t (scan K p p.size) = scan K p p.size := by
      funext i
      have := p.bound i
      simp [add,scan,this]
    unfold raises; rw [eq]; omega
  obtain ⟨w,_,a,b⟩ := blocker h _ stop
  have eq : scan K p (p.pos w) = base p w K := by
    funext i; exact propext or_comm
  rw [eq] at a b
  let J := base p w K
  have c : add t (add w J) = add w (add t J) := by funext i; unfold add; grind
  have s := M.step w (add t J)
  have := M.step w J
  change M.r J < M.r (add t J) at a
  change ¬ M.r (add w J) < M.r (add t (add w J)) at b
  rw [c] at b
  refine ⟨w,?_⟩
  change M.r J < M.r (add w J) ∧ ¬ M.r (add t J) < M.r (add w (add t J))
  omega

theorem mono (a : flipAt M p x I t) (b : flipAt M p y K t) (s : Sub I K) :
    p.pos y ≤ p.pos x := by
  apply Nat.le_of_not_gt
  intro lt
  apply (rev a).2.2
  refine Rank.smaller ?_ (rev b).2.1
  rintro i (rfl|h)
  · exact Or.inl lt
  · exact h.imp (fun u => Nat.lt_trans u lt) (s i)

theorem side {a c : α} (s : Sub I K)
    (left : flipAt M p a I t) (gone : ¬ raises M a (base p a K))
    (last : flipAt M p c (add u K) t) (live : raises M c (add t (base p c K)))
    (mid : flipAt M p x K t) :
    p.pos c < p.pos x ∧ p.pos x < p.pos a := by
  have l := mono mid last (fun _ h => Or.inr h)
  have r := mono left mid s
  exact ⟨Nat.lt_of_le_of_ne l (fun e => mid.2 (p.inj e ▸ live)),
    Nat.lt_of_le_of_ne r (fun e => gone (p.inj e ▸ mid.1))⟩


theorem compareClocks {c : α} (a : flipAt M p x K t) (b : flipAt M p y K u)
    (last : flipAt M p c (add u K) t) (r : p.pos c < p.pos y) :
    p.pos x ≤ p.pos y := by
  apply Nat.le_of_not_gt
  intro lt
  let J := base p x K
  have g : M.r J < M.r (add t J) := (rev a).2.1
  have h : ¬ raises M t (add u J) := by
    intro e
    apply (rev last).2.2
    refine Rank.smaller ?_ e
    rintro i (rfl|k|k)
    · exact Or.inr (Or.inl (Nat.lt_trans r lt))
    · exact Or.inr (Or.inl (Nat.lt_trans k (Nat.lt_trans r lt)))
    · exact k.imp_right Or.inr
  have f : ¬ raises M u J := by
    intro e
    apply (rev b).2.2
    refine Rank.smaller ?_ e
    rintro i (rfl|k)
    · exact Or.inl lt
    · exact k.imp_left (fun k => Nat.lt_trans k lt)
  have eq : add u (add t J) = add t (add u J) := by funext i; unfold add; grind
  have d := M.step u (add t J)
  rw [eq] at d
  unfold raises at f h
  omega

/-- The same intermediate column takes either winner when it goes first. -/
theorem bridge {a b c : α} {L : Mask α} (s : Sub I K) (v : Sub L K)
    (left : flipAt M p a I t) (right : flipAt M p b L u)
    (ga : ¬ raises M a (base p a K)) (gb : ¬ raises M b (base p b K))
    (ct : flipAt M p c (add u K) t) (cu : flipAt M p c (add t K) u) :
    ∃ w, win M p w ∧ flipAt M p w K t ∧ flipAt M p w K u ∧
      p.pos c < p.pos w ∧ p.pos w < p.pos a ∧ p.pos w < p.pos b := by
  obtain ⟨x,hx⟩ := threshold (M := M) (t := t) (K := K)
    (Rank.smaller (fun _ k => Or.inr (Or.inr k)) (rev ct).2.1) p
  obtain ⟨y,hy⟩ := threshold (M := M) (t := u) (K := K)
    (Rank.smaller (fun _ k => Or.inr (Or.inr k)) (rev cu).2.1) p
  have live (z : α) : add z (base p c K) = base p c (add z K) := by
    funext i; unfold base add; grind
  have lt := side s left ga ct ((live t).symm ▸
    (show raises M c (base p c (add t K)) from cu.1)) hx
  have rt := side v right gb cu ((live u).symm ▸
    (show raises M c (base p c (add u K)) from ct.1)) hy
  have eq : x = y := p.inj (Nat.le_antisymm (compareClocks hx hy ct rt.1)
    (compareClocks hy hx cu lt.1))
  subst y
  exact ⟨x,Rank.smaller (fun _ h => Or.inl h) hx.1,hx,hy,lt.1,lt.2,rt.2⟩


open ExchangeCover SwapComponents HallDelay

theorem targetTrigger {R A : α → α → Prop} {S L : Mask α} {c : α} {q : Order α}
    (hq : respects R q) (j : Nat)
    (anc : ∀ i, q.pos i < j → S i → A i c ∧ i ≠ c)
    (targets : ∀ i, win M q i → q.pos i < j → raises M i (scan L q (q.pos i)) →
      ¬ raises M i (add c (scan L q (q.pos i))) → S i)
    (before : ∀ i, q.pos i < j → p.pos i < p.pos c → L i)
    (wc : win M p c) (legal : ideal R L) (free : avail R L c)
    (start : raises M c L) (dead : ¬ raises M c (scan L q j)) :
    partner M R A S p c := by
  obtain ⟨z,zj,w,l⟩ := blocker start j dead
  let J := scan L q (q.pos z)
  have fresh : ¬ J z := by
    intro h
    have eq : add z J = J := by funext i; unfold add; grind
    exact l (eq.symm ▸ (show raises M c J from w))
  have comm : add z (add c J) = add c (add z J) := by funext i; unfold add; grind
  change M.r J < M.r (add c J) at w
  change ¬ M.r (add z J) < M.r (add c (add z J)) at l
  have step := M.step z (add c J)
  rw [comm] at step
  have wz : M.r J < M.r (add z J) := by omega
  have blocked : ¬ raises M z (add c J) := by
    unfold raises
    have := M.step z J
    rw [comm]; omega
  have sz := targets z (Rank.smaller (fun _ h => Or.inr h) wz) zj wz blocked
  obtain ⟨az,same⟩ := anc z zj sz
  have nc : ¬ J c := by
    intro h
    have eq : add c J = J := by funext i; unfold add; grind
    rw [eq] at w
    omega
  have lt : p.pos c < p.pos z := by
    have neq : p.pos z ≠ p.pos c := fun e => same (p.inj e)
    have neg : ¬ p.pos z < p.pos c := fun e => fresh (Or.inl (before z zj e))
    omega
  refine ⟨wc,z,sz,⟨same,J,?_,⟨fresh,?_⟩,⟨nc,?_⟩,?_⟩,az,lt⟩
  · exact fun i k e h => h.imp (legal i k e) (Nat.lt_trans (hq i k e))
  · exact fun i e => Or.inr (hq i z e)
  · exact fun i e => Or.inl (free.2 i e)
  · rw [comm]; omega

theorem activeTrigger {R A : α → α → Prop} {S L : Mask α} {c : α} {q : Order α}
    (hq : respects R q) (j : Nat)
    (anc : ∀ i, q.pos i < j → A i c ∧ q.pos i < q.pos c)
    (targets : ∀ i, win M q i → q.pos i < j → raises M i (scan L q (q.pos i)) →
      ¬ raises M i (add c (scan L q (q.pos i))) → S i)
    (before : ∀ i, q.pos i < j → p.pos i < p.pos c → L i)
    (wc : win M p c) (legal : ideal R L) (free : avail R L c)
    (start : raises M c L) (dead : ¬ raises M c (scan L q j)) :
    partner M R A S p c := by
  exact targetTrigger hq j (fun i h _ => ⟨(anc i h).1,
    fun e => Nat.lt_irrefl _ (e ▸ (anc i h).2)⟩) targets before wc legal free start dead

theorem trigger {R A : α → α → Prop} {S L : Mask α} {c : α} {q : Order α}
    (hq : respects R q) (j : Nat)
    (anc : ∀ i, q.pos i < j → A i c ∧ q.pos i < q.pos c)
    (targets : ∀ i, win M q i → q.pos i < j → S i)
    (before : ∀ i, q.pos i < j → p.pos i < p.pos c → L i)
    (wc : win M p c) (legal : ideal R L) (free : avail R L c)
    (start : raises M c L) (dead : ¬ raises M c (scan L q j)) :
    partner M R A S p c := by
  exact activeTrigger hq j anc (fun i w h _ _ => targets i w h) before wc legal free start dead

/-- A later winner b cannot finish spanning the middle column c
with help only from its compulsory ancestors. -/
theorem eliminate {R A : α → α → Prop} {S L : Mask α} {b c : α} {q : Order α}
    (hq : respects R q) (j : Nat)
    (anc : ∀ i, q.pos i < j → A i c ∧ q.pos i < q.pos c)
    (targets : ∀ i, win M q i → q.pos i < j → S i)
    (before : ∀ i, q.pos i < j → p.pos i < p.pos c → L i)
    (wc : win M p c) (wb : win M p b) (cb : p.pos c < p.pos b)
    (prior : ∀ i, L i → p.pos i < p.pos b)
    (legal : ideal R (add b L)) (free : avail R (add b L) c)
    (live : raises M c L) (dead : ¬ raises M c (scan (add b L) q j)) :
    partner M R A S p c := by
  have start : raises M c (add b L) := by
    have rb : raises M b (add c L) := Rank.smaller
      (fun i h => h.elim (fun e => e.symm ▸ cb) (prior i)) wb
    have comm : add b (add c L) = add c (add b L) := by funext i; unfold add; grind
    have := M.step b L
    unfold raises at *
    rw [comm] at rb
    omega
  exact trigger hq j anc targets (fun i h e => Or.inr (before i h e))
    wc legal free start dead

end LinearMatroid.HallTiming
