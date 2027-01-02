import LinearMatroid.AnchorBarrier

/-! Find a genuine loss at a single pivot by comparisons to that pivot.
The only information about outsiders is a Boolean answer per label. -/
namespace LinearMatroid.AnchorBallot
open AnchorBarrier
variable {α : Type}

inductive Test (X : Mask α) : ((Mask α → Prop) → Prop) → (Mask α → Prop) → Nat → Prop where
  | stop {g p n} : g p → Test X g p n
  | ask {g p n} (x : α) : X x →
      Test X g (fun w => p w ∧ w x) n →
      Test X g (fun w => p w ∧ ¬ w x) n → Test X g p (n+1)

/-- w partitions all labels other than y. On the reverse side y itself
must be omitted, so use a fixed outsider mask for both answers. -/
def decides (M N : Rank α) (X F G : Mask α) (y : α) (p : Mask α → Prop) :=
  (∀ w, p w → ¬ gain M (fun z => F z ∨ (X z ∧ w z)) y) ∨
  (∀ w, p w → ¬ gain N (fun z => G z ∨ (X z ∧ ¬ w z)) y)

theorem search (M N : Rank α) (X F G : Mask α) (y : α) (m : Nat)
    (left : ∀ A, M.r A ≤ m) (right : ∀ A, N.r A ≤ m)
    (escape : ∀ A B, Sub F A → Sub G B → gain M A y → gain N B y →
      ∃ x, X x ∧ gain M A x ∧ gain N B x)
    (n : Nat) (A B : Mask α) (p : Mask α → Prop)
    (fa : Sub F A) (gb : Sub G B)
    (ca : ∀ w, p w → Sub A (fun z => F z ∨ (X z ∧ w z)))
    (cb : ∀ w, p w → Sub B (fun z => G z ∨ (X z ∧ ¬ w z)))
    (budget : 2*m ≤ M.r A + N.r B + n + 1) :
    Test X (decides M N X F G y) p n := by
  induction n generalizing A B p with
  | zero =>
    apply Test.stop
    by_cases l : gain M A y
    · have := left (add y A)
      have := right (add y B)
      apply Or.inr
      intro w hw h
      have r := Rank.smaller (cb w hw) h
      unfold gain at l
      omega
    · exact .inl (fun w hw h => l (Rank.smaller (ca w hw) h))
  | succ n ih =>
    by_cases l : gain M A y
    · by_cases r : gain N B y
      · obtain ⟨x,hx,u,v⟩ := escape A B fa gb l r
        unfold gain at u v
        apply Test.ask x hx
        · apply ih (add x A) B _ (fun z hz => .inr (fa z hz)) gb
          · intro w hw z hz
            rcases hz with eq|h
            · subst z; exact .inr ⟨hx,hw.2⟩
            · exact ca w hw.1 z h
          · exact fun w hw => cb w hw.1
          · omega
        · apply ih A (add x B) _ fa (fun z hz => .inr (gb z hz))
          · exact fun w hw => ca w hw.1
          · intro w hw z hz
            rcases hz with eq|h
            · subst z; exact .inr ⟨hx,hw.2⟩
            · exact cb w hw.1 z h
          · omega
      · exact .stop (.inr (fun w hw h => r (Rank.smaller (cb w hw) h)))
    · exact .stop (.inl (fun w hw h => l (Rank.smaller (ca w hw) h)))

theorem one (M N : Rank α) (F G Y : Mask α) (y : α) (xs : List α) (m : Nat)
    (mm : RectangleSpan.Mono M) (mn : RectangleSpan.Mono N)
    (left : ∀ A, M.r A ≤ m) (right : ∀ A, N.r A ≤ m)
    (exclude : ∀ A B : Mask α, (∀ z, Y z → z ≠ y → A z ∨ B z) →
      (∀ x ∈ xs, A x ∨ B x) → ¬(gain M A y ∧ gain N B y))
    (split : ∀ z, Y z → z ≠ y → F z ∨ G z)
    (init : m ≤ M.r F + N.r G + 1) :
    Test (fun x => x ∈ xs) (decides M N (fun x => x ∈ xs) F G y) (fun _ => True) m := by
  apply search M N _ F G y m left right _ m F G _ (fun _ h => h) (fun _ h => h)
  · exact fun _ _ _ h => .inl h
  · exact fun _ _ _ h => .inl h
  · omega
  · intro A B fa gb l r
    exact AnchorBarrier.escape M N mm mn xs Y y exclude A B l r
      (fun z hz ne => Or.imp (fa z) (gb z) (split z hz ne))

/-- At the first good scale, keeping an untested incumbent is safe.
At any later nonempty scale the incumbent is protected. -/
theorem admission {r next challenger sep incumbent result : Nat}
    (good : challenger ≤ 25*r) (triangle : incumbent ≤ sep + challenger)
    (decision : (sep ≤ 100*r ∧ result = incumbent) ∨ result = challenger)
    (larger : 8*r ≤ next) :
    result ≤ 125*r ∧ result ≤ 25*next := by
  rcases decision with h | h <;> omega

/-- Credits for a whole level of the knockout with confidence cost
linear in its depth. At most half as many advance. -/
theorem credit {level alive pairs : Nat} (shrink : 2*pairs ≤ alive) :
    pairs*(level+1) + pairs*(level+3) ≤ alive*(level+2) := by
  have h := Nat.mul_le_mul_right (level+2) shrink
  rw [Nat.mul_assoc] at h
  simp only [Nat.mul_add] at h ⊢
  omega

end LinearMatroid.AnchorBallot
