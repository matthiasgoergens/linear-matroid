import LinearMatroid.HallTiming

/-! The last column need not be inserted. Its dot protects one
intermediate step in a scan of the middle column's ancestors. -/
namespace LinearMatroid.HallTwo
open InversionMatch DirectExchange ExchangeCover SwapComponents HallDelay HallSwitch HallTiming
variable {α : Type} {M : Rank α} {p : Order α} {a b c u t : α} {B D : Mask α}

theorem persist (l : raises M c D) (h : raises M u (add c D)) :
    raises M c (add u D) := by
  have comm : add u (add c D) = add c (add u D) := by funext i; unfold add; grind
  have := M.step u D
  unfold raises at *
  rw [comm] at h
  omega

theorem substitute (h : ¬ raises M t D) (k : ¬ raises M c (add t D)) :
    ¬ raises M c D := by
  have comm : add t (add c D) = add c (add t D) := by funext i; unfold add; grind
  have s := M.step t (add c D)
  rw [comm] at s
  unfold raises at *
  omega

theorem lastStep {R A : α → α → Prop} {S E : Mask α} {q r : Order α}
    (hq : respects R q) (hr : respects R r) (i j : Nat)
    (left : ∀ v, q.pos v < i → A v c ∧ q.pos v < q.pos c)
    (right : ∀ v, r.pos v < j → A v c ∧ r.pos v < r.pos c)
    (ls : ∀ v, win M q v → q.pos v < i → S v)
    (rs : ∀ v, win M r v → r.pos v < j → S v)
    (lp : ∀ v, q.pos v < i → p.pos v < p.pos c → E v)
    (rp : ∀ v, r.pos v < j → p.pos v < p.pos c → E v)
    (wc : win M p c) (wa : win M p a)
    (ca : p.pos c < p.pos a) (ab : p.pos a < p.pos b)
    (prior : ∀ v, E v → p.pos v < p.pos a)
    (legal : ideal R (add a E)) (free : avail R (add a E) c)
    (legalU : ideal R (add u (scan (add a E) r j)))
    (freeU : avail R (add u (scan (add a E) r j)) c)
    (live : raises M c E)
    (protect : flipAt M p b (fun v => r.pos v < j) u)
    (recover : ¬ raises M t (scan (add a E) q i))
    (span : ¬ raises M c (add t (scan (add u (scan (add a E) r j)) q i))) :
    partner M R A S p c := by
  by_cases e : raises M c (scan (add a E) r j)
  · have hu : raises M u (add c (scan (add a E) r j)) := by
      refine Rank.smaller ?_ (rev protect).2.1
      rintro v (rfl|(rfl|h)|h)
      · exact Or.inl (Nat.lt_trans ca ab)
      · exact Or.inl ab
      · exact Or.inl (Nat.lt_trans (prior _ h) ab)
      · exact Or.inr h
    have kill : ¬ raises M t (scan (add u (scan (add a E) r j)) q i) := by
      intro h
      apply recover
      exact Rank.smaller (fun _ z => z.imp_left (fun k => Or.inr (Or.inl k))) h
    exact trigger hq i left ls (fun v h g => Or.inr (Or.inl (Or.inr (lp v h g))))
      wc legalU freeU (persist e hu) (substitute kill span)
  · exact eliminate hr j right rs rp wc wa ca prior legal free live e

end LinearMatroid.HallTwo
