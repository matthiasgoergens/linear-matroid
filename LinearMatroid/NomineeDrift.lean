import LinearMatroid.RankPath

/-! A nominee can only move later in the order. Test a deadline before
each independent release. Successful tests pay for slow remaining rows. -/
namespace LinearMatroid.NomineeDrift
open LocalOrder Classical
noncomputable section
variable {α : Type}

/-- D is the set of other contractions. The free prefix count increases
upon releasing i exactly when the nominee is in the prefix. -/
theorem before (M : Rank α) (i : α) (D A : Mask α) (t : List α)
    (ind : M.r (add i D) = M.r D + 1) :
    tally (pick M (add i D) A) t < tally (pick M D A) t ↔
      M.r (add i (pool D A t)) = M.r (pool D A t) := by
  have h := total M (add i D) A t
  rw [show pool (add i D) A t = add i (pool D A t) by
    funext y; simp [pool,add,or_assoc]] at h
  have := total M D A t
  have := M.step i (pool D A t)
  omega

theorem earlier (M : Rank α) (i : α) {E D : Mask α} (A : Mask α) (t : List α)
    (sub : Sub E D) (ei : M.r (add i E) = M.r E + 1)
    (di : M.r (add i D) = M.r D + 1)
    (late : tally (pick M (add i E) A) t < tally (pick M E A) t) :
    tally (pick M (add i D) A) t < tally (pick M D A) t := by
  rw [before M i D A t di]
  rw [before M i E A t ei] at late
  have := M.diminish i (pool E A t) (pool D A t) (fun y a => a.imp (sub y) id)
  have := M.step i (pool D A t)
  omega

/-- Every node has a no branch of weight c and a yes branch of weight
one. Only marked nodes contribute to the counts. -/
inductive Test where
  | stop
  | step (mark : Bool) (no yes : Test)

def mass (c : Nat) (f : Nat → Nat → Nat) : Test → Nat
  | .stop => f 0 0
  | .step b no yes =>
    c * mass c (fun m k => f (m+b.toNat) k) no +
      mass c (fun m k => f m (k+b.toNat)) yes

def level : Test → Nat → Prop
  | .stop, n => n = 0
  | .step _ no yes, n => ∃ d, n = d+1 ∧ level no d ∧ level yes d

theorem fair (c u v : Nat) (T : Test) (n : Nat) (ok : level T n) :
    mass c (fun m _ => m+u) T + (c+1)^n * v =
    mass c (fun _ k => c*k+v) T + (c+1)^n * u := by
  induction T generalizing n u v with
  | stop => simp [mass,show n = 0 from ok,Nat.add_comm]
  | step b no yes ih jh =>
    obtain ⟨d,rfl,a,z⟩ := ok
    have l := congrArg (c * ·) (ih (b.toNat+u) v d a)
    have r := jh u (c*b.toNat+v) d z
    simp only [mass,Nat.mul_add,Nat.add_assoc,Nat.pow_succ,Nat.mul_comm _ (c+1),
      Nat.add_mul,Nat.one_mul] at l r ⊢
    simp only [Nat.mul_left_comm c ((c+1)^d), Nat.mul_assoc] at l r ⊢
    omega

/-- Exponential test with factors (2c+1)/(2c) and 1/2.
The remaining powers clear the common denominator. -/
def bet (c n m k : Nat) := (2*c+1)^m * c^k * (2*c)^(n-(m+k))

theorem moment (c : Nat) (T : Test) (n : Nat) (ok : level T n) :
    mass c (bet c n) T = ((c+1)*(2*c))^n := by
  induction T generalizing n with
  | stop => simp [mass,bet,show n = 0 from ok]
  | step b no yes ih jh =>
    obtain ⟨d,rfl,a,z⟩ := ok
    have scale (U : Test) (f : Nat → Nat → Nat) (r : Nat) :
        mass c (fun m k => r * f m k) U = r * mass c f U := by
      clear ih jh a z
      induction U generalizing f with
      | stop => rfl
      | step _ _ _ h g => simp only [mass,h,g,Nat.mul_add,Nat.mul_left_comm c r]
    have slack (U : Test) (e : level U d) :
        mass c (bet c (d+1)) U = (2*c) * mass c (bet c d) U := by
      rw [← scale]
      suffices aux : ∀ (V : Test) (s : Nat), level V s → ∀ (f g : Nat → Nat → Nat),
          (∀ m k, m+k ≤ s → f m k = g m k) → mass c f V = mass c g V by
        apply aux U d e
        intro m k h
        unfold bet
        rw [show d+1-(m+k) = d-(m+k)+1 by omega,Nat.pow_succ]
        ac_rfl
      intro V
      induction V with
      | stop => intro s _ f g eq; exact eq 0 0 (Nat.zero_le _)
      | step b _ _ l r =>
        intro s e f g eq
        obtain ⟨t,rfl,lok,rok⟩ := e
        simp only [mass]
        rw [l t lok _ (fun m k => g (m+b.toNat) k) (by
              intro m k h; apply eq; cases b <;> simp <;> omega),
            r t rok _ (fun m k => g m (k+b.toNat)) (by
              intro m k h; apply eq; cases b <;> simp <;> omega)]
    cases b
    · simp only [mass,Bool.toNat_false,Nat.add_zero,slack no a,slack yes z,ih d a,jh d z]
      rw [Nat.pow_succ,Nat.mul_comm _ ((c+1)*(2*c)),Nat.add_mul,Nat.one_mul]
      simp only [Nat.add_mul,Nat.mul_assoc]
    · have l : (fun m k => bet c (d+1) (m+1) k) = (fun m k => (2*c+1) * bet c d m k) := by
        funext m k
        unfold bet
        rw [show d+1-(m+1+k) = d-(m+k) by omega,Nat.pow_succ]
        ac_rfl
      have r : (fun m k => bet c (d+1) m (k+1)) = (fun m k => c * bet c d m k) := by
        funext m k
        unfold bet
        rw [show d+1-(m+(k+1)) = d-(m+k) by omega,Nat.pow_succ]
        ac_rfl
      simp only [mass,Bool.toNat_true,l,r,scale,ih d a,jh d z]
      rw [Nat.pow_succ,Nat.mul_comm _ ((c+1)*(2*c))]
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm c 2]
      omega

end
end LinearMatroid.NomineeDrift

/-- Probe the earlier sample with rate 1/1024. Independently release
each remaining row with probability 1/2. Slow rows move by at most
three winner positions. Expectations can have a common denominator. -/
theorem LinearMatroid.NomineeDrift.budget (q slow distinct : Nat)
    (many : q ≤ 5 * slow) (cap : slow ≤ 4 * distinct) :
    2 * (2 * 11 * q) ≤ 1024 * distinct := by omega

namespace LinearMatroid.NomineeDrift

/-- Greedy matching during a segment. A no consumes a token when
available. A yes creates one. The stop decision precedes the next bit. -/
inductive Segment where
  | stop
  | step (no yes : Segment)

def misses : Segment → Nat → Rat
  | .stop, _ => 0
  | .step no yes, b =>
      ((if b = 0 then 1 else 0) + misses no (b-1) + 2 * misses yes (b+1))/3

def reserve (b : Nat) : Rat := (1/2 : Rat)^b

theorem walk (T : Segment) (b : Nat) : misses T b ≤ reserve b := by
  induction T generalizing b with
  | stop =>
    simp only [misses,reserve]
    induction b with
    | zero => simp; grind
    | succ n ih => rw [Rat.pow_succ]; grind
  | step no yes l r =>
    rw [misses]
    have x := l (b-1)
    have y := r (b+1)
    cases b with
    | zero =>
      simp [reserve] at x y ⊢; grind
    | succ b =>
      simp only [Nat.succ_sub_one, Nat.succ_ne_zero, ite_false,reserve,Rat.pow_succ] at *
      grind

/-- At a successful coin the next nominee must be strictly dearer.
A token from within the same price segment fits every later failure. -/
theorem fits (old start next token now last : Nat)
    (bucket : old ≤ start) (strict : start < token)
    (advance : token < now) (drift : now ≤ last) (endOfSegment : now < next) :
    old < token ∧ token < last ∧ token < next := by omega

theorem matchingBudget (q unmatched distinct : Nat)
    (many : q ≤ 10 * unmatched) (cap : unmatched ≤ 2 * distinct) :
    2 * (2 * 11 * q) ≤ 1024 * distinct := by omega

end LinearMatroid.NomineeDrift
