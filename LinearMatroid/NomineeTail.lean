import LinearMatroid.ReleaseTail
import LinearMatroid.NomineeDrift

/-! A geometric tail for the worst deadline shortfall. The input interface
records the strict prefix counts of a release process and the price index
of its single new label. -/
namespace LinearMatroid.NomineeTail
open Classical ReleaseTail
noncomputable section
variable {α : Type}

structure Process (α : Type) where
  date : Mask α → α → Nat
  count : Mask α → Nat → Nat
  zero : ∀ S, count S 0 = 0
  mono : ∀ S T, Sub S T → ∀ z, count S z ≤ count T z
  inc : ∀ S T, Sub S T → ∀ i, ¬ T i → date S i ≤ date T i
  step : ∀ S i, ¬ S i → ∀ z,
    count (add i S) z = count S z + if date S i < z then 1 else 0
  gone : ∀ S i j, ¬ S i → ¬ S j → i ≠ j → date (add i S) j ≠ date S i

def demand (P : Process α) (xs : List α) (T : Mask α) (z : Nat) :=
  (xs.filter (fun i => decide (¬ T i ∧ P.date T i ≤ z))).length

def bad (P : Process α) (xs : List α) (S T : Mask α) (k : Nat) :=
  ∃ z, P.count T z + k ≤ P.count S z + demand P xs T z

def valid (xs : List α) (S T : Mask α) :=
  Sub S T ∧ ∀ i, T i → S i ∨ i ∈ xs

def prob (f : Mask α → Prop) (xs : List α) (S : Mask α) :=
  mean (2/3) (fun T => if f T then 1 else 0) xs S

theorem perm (f : Mask α → Prop) {xs ys : List α} (h : xs.Perm ys) (S : Mask α) :
    prob f xs S = prob f ys S := by
  induction h generalizing S with
  | nil => rfl
  | cons i _ ih =>
    change avg _ (prob f _ S) (prob f _ (add i S)) = avg _ (prob f _ S) (prob f _ (add i S))
    rw [ih,ih]
  | swap i j t =>
    simp only [prob,mean,avg,show add i (add j S) = add j (add i S) by
      funext x; simp [add,or_left_comm]]
    grind
  | trans _ _ h g => rw [h,g]

theorem minimum (d : α → Nat) (x : α) (xs : List α) :
    ∃ i t, (x::xs).Perm (i::t) ∧ ∀ j ∈ t, d i ≤ d j := by
  induction xs generalizing x with
  | nil => exact ⟨x,[],.refl _,by simp⟩
  | cons y ys ih =>
    obtain ⟨i,t,p,h⟩ := ih y
    by_cases b : d x ≤ d i
    · exact ⟨x,i::t,.cons _ p,fun j m => (List.mem_cons.mp m).elim
        (fun e => e.symm ▸ b) (fun e => Nat.le_trans b (h j e))⟩
    · exact ⟨i,x::t,(List.Perm.cons x p).trans (.swap _ _ _),by
        intro j m
        rcases List.mem_cons.mp m with rfl | m
        · omega
        · exact h _ m⟩

theorem cost (P : Process α) (n : Nat) (xs : List α) (len : xs.length = n)
    (nd : xs.Nodup) (S : Mask α) (off : ∀ i ∈ xs, ¬ S i)
    (k : Nat) (f : Mask α → Prop)
    (bound : ∀ T, valid xs S T → f T → bad P xs S T k) :
    prob f xs S ≤ (1/2 : Rat)^k := by
  induction n generalizing xs S k f with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero len
    subst xs
    simp only [prob,mean]
    split
    next h =>
      obtain ⟨z,hz⟩ := bound S ⟨fun _ a => a,fun _ a => .inl a⟩ h
      simp [demand] at hz
      have : k = 0 := by omega
      simp [this]
    next =>
      clear bound
      induction k with
      | zero => simp; grind
      | succ k ih => rw [Rat.pow_succ]; grind
  | succ n ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      obtain ⟨i,t,p,small⟩ := minimum (P.date S) x xs
      have same : ∀ T z, demand P (x::xs) T z = demand P (i::t) T z :=
        fun T z => (p.filter _).length_eq
      have use : ∀ T, valid (i::t) S T → f T → bad P (i::t) S T k := by
        intro T v e
        obtain ⟨z,h⟩ := bound T ⟨v.1,fun j a => (v.2 j a).imp_right p.mem_iff.mpr⟩ e
        exact ⟨z,by rw [← same]; exact h⟩
      have no := off i (p.mem_iff.mpr (by simp))
      have rest : ∀ j ∈ t, ¬ S j := fun j m => off j (p.mem_iff.mpr (by simp [m]))
      have ⟨fresh,nt⟩ := List.nodup_cons.mp (p.nodup_iff.mp nd)
      have lt : t.length = n := by have := p.length_eq; simp at this len; omega
      rw [perm f p]
      change avg (2/3) (prob f t S) (prob f t (add i S)) ≤ _
      have trivialBound (A : Mask α) (a : ∀ j ∈ t, ¬ A j) : prob f t A ≤ 1 := by
        have := ih t lt nt A a 0 f (by
          intro T v _
          refine ⟨0,?_⟩
          have eq : P.count T 0 = P.count A 0 := by
            rw [P.zero,P.zero]
          omega)
        simpa using this
      cases k with
      | zero =>
        have l := trivialBound S rest
        have r := trivialBound (add i S) (by
          intro j m h
          exact h.elim (fun e => fresh (e ▸ m)) (rest j m))
        simp only [avg]; rw [Rat.pow_zero]; grind
      | succ k =>
        have l := ih t lt nt S rest k f (by
          intro T v e
          obtain ⟨z,h⟩ := use T ⟨v.1,fun j a => (v.2 j a).imp_right (List.mem_cons_of_mem i)⟩ e
          refine ⟨z,?_⟩
          simp only [demand,List.filter_cons] at h ⊢
          split at h <;> (try simp only [List.length_cons] at h) <;> omega)
        have r := ih t lt nt (add i S)
          (fun j m h => h.elim (fun e => fresh (e ▸ m)) (rest j m)) (k+2) f (by
          intro T v e
          have st : Sub S T := fun j a => v.1 j (.inr a)
          obtain ⟨z,h⟩ := use T ⟨st,by
            intro j a
            rcases v.2 j a with (b|b)|b
            · exact .inr (List.mem_cons.mpr (.inl b))
            · exact .inl b
            · exact .inr (List.mem_cons.mpr (.inr b))⟩ e
          have it := v.1 i (Or.inl rfl)
          have eq : demand P (i::t) T z = demand P t T z := by simp [demand,it]
          rw [eq] at h
          have pos : 0 < demand P t T z := by
            have := P.mono S T st z
            omega
          obtain ⟨j,m⟩ := List.exists_mem_of_length_pos pos
          obtain ⟨jt,b⟩ := List.mem_filter.mp m
          obtain ⟨absent,cheap⟩ := of_decide_eq_true b
          have different : i ≠ j := by intro a; exact fresh (a.symm ▸ jt)
          have a := small j jt
          have b := P.inc S (add i S) (fun _ u => .inr u) j (fun u => absent (v.1 j u))
          have c := P.gone S i j no (rest j jt) different
          have d := P.inc _ T v.1 j absent
          have early : P.date S i < z := by omega
          exact ⟨z,by rw [P.step S i no z,ite_eq_left early]; omega⟩)
        simp only [avg,Rat.pow_succ] at r ⊢
        grind

theorem tail (P : Process α) (xs : List α) (nd : xs.Nodup) (S : Mask α)
    (off : ∀ i ∈ xs, ¬ S i) (k : Nat) :
    prob (fun T => bad P xs S T k) xs S ≤ (1/2 : Rat)^k :=
  cost P _ xs rfl nd S off k _ (fun _ _ h => h)

/-- Starting the group earlier increases its supply at every cutoff.
The same final deadlines work even if the schedule depends on all coins. -/
theorem advance (P : Process α) (xs : List α) (U V S T : Mask α)
    (sub : Sub U S) (off : ∀ i ∈ xs, ¬ S i)
    (u : ∀ i, V i ↔ U i ∨ i ∈ xs) (s : ∀ i, T i ↔ S i ∨ i ∈ xs)
    (z : Nat) :
    P.count T z + P.count U z ≤ P.count V z + P.count S z := by
  induction xs generalizing U S with
  | nil =>
    rw [show V = U by funext i; simp [u],show T = S by funext i; simp [s]]
    omega
  | cons i t ih =>
    have ni := off i (by simp)
    have nu : ¬ U i := fun a => ni (sub i a)
    have su := P.step U i nu z
    have ss := P.step S i ni z
    have le := P.inc U S sub i ni
    by_cases dup : i ∈ t
    · exact ih U S sub (fun j m => off j (by simp [m]))
        (fun j => by rw [u,List.mem_cons]; grind)
        (fun j => by rw [s,List.mem_cons]; grind)
    have b := ih (add i U) (add i S) (fun j a => a.imp_right (sub j))
      (by intro j m h; exact h.elim (fun e => dup (e ▸ m)) (off j (by simp [m])))
      (fun j => by simp [u,add]; grind)
      (fun j => by simp [s,add]; grind)
    split at su <;> split at ss <;> omega

open LocalOrder
variable {ι : Type}

/-- Prefixes are given cheapest first, each stored in reverse. C lists
the contractions. Releasing a row removes one independent element. -/
structure Data (ι α : Type) where
  M : Rank α
  row : ι → α
  C : Mask ι → Mask α
  anti : ∀ S T, Sub S T → Sub (C T) (C S)
  pop : ∀ S i, ¬ S i → C S = add (row i) (C (add i S))
  drop : ∀ S i, ¬ S i → M.r (C S) = M.r (C (add i S)) + 1
  cut : Nat → List α
  empty : cut 0 = []
  next : ∀ n, cut (n+1) = cut n ∨ ∃ x, cut (n+1) = x :: cut n
  full : ∃ n, ∀ x, x ∈ cut n

namespace Data
variable (D : Data ι α)

def hits (S : Mask ι) (z : Nat) := tally (pick D.M (D.C S) allItems) (D.cut z)

theorem unit (S : Mask ι) (z : Nat) :
    D.hits S z ≤ D.hits S (z+1) ∧ D.hits S (z+1) ≤ D.hits S z + 1 := by
  unfold hits
  rcases D.next z with e | ⟨x,e⟩
  · rw [e]; omega
  · rw [e,tally]; split <;> omega

theorem gap (S : Mask ι) (i : ι) (a : ¬ S i) (z : Nat) :
    D.hits S z ≤ D.hits (add i S) z ∧ D.hits (add i S) z ≤ D.hits S z + 1 := by
  have b := total D.M (D.C S) allItems (D.cut z)
  have c := total D.M (D.C (add i S)) allItems (D.cut z)
  have e : pool (D.C S) allItems (D.cut z) =
      add (D.row i) (pool (D.C (add i S)) allItems (D.cut z)) := by
    rw [D.pop S i a]
    funext y; simp [pool,add,or_assoc]
  rw [e] at b
  have := D.M.step (D.row i) (pool (D.C (add i S)) allItems (D.cut z))
  have := D.drop S i a
  unfold hits
  omega

theorem spreads (S : Mask ι) (i : ι) (z w : Nat) (le : z ≤ w)
    (h : D.hits S z < D.hits (add i S) z) :
    D.hits S w < D.hits (add i S) w := by
  induction le with
  | refl => exact h
  | @step l _ ih =>
    unfold hits at *
    rcases D.next l with e | ⟨x,e⟩
    · rwa [e]
    rw [e,tally,tally]
    have := RankPath.persist D.M (D.anti S (add i S) (fun _ p => .inr p)) allItems x (D.cut l)
    split <;> split <;> first | omega | grind

theorem first (S : Mask ι) (i : ι) (a : ¬ S i) :
    ∃ k, ∀ z, D.hits S z < D.hits (add i S) z ↔ k < z := by
  obtain ⟨n,f⟩ := D.full
  have h : D.hits S n < D.hits (add i S) n := by
    have := RankPath.count D.M (D.cut n) f (show Sub (D.C S) allItems from fun _ _ => trivial)
    have := RankPath.count D.M (D.cut n) f (show Sub (D.C (add i S)) allItems from fun _ _ => trivial)
    have := D.drop S i a
    unfold hits
    omega
  clear f
  induction n with
  | zero => simp [hits,D.empty,tally] at h
  | succ n ih =>
    by_cases b : D.hits S n < D.hits (add i S) n
    · exact ih b
    exact ⟨n,fun z => ⟨fun p => Nat.lt_of_not_ge (fun le => b (D.spreads S i z n le p)),
      fun le => D.spreads S i _ z le h⟩⟩

def price (S : Mask ι) (i : ι) :=
  if a : ¬ S i then (D.first S i a).choose else 0

theorem spec (S : Mask ι) (i : ι) (a : ¬ S i) (z : Nat) :
    D.hits S z < D.hits (add i S) z ↔ D.price S i < z := by
  simp only [price,dite_eq_left a]
  exact (D.first S i a).choose_spec z

theorem increment (S : Mask ι) (i : ι) (a : ¬ S i) (z : Nat) :
    D.hits (add i S) z = D.hits S z + if D.price S i < z then 1 else 0 := by
  have := D.spec S i a z
  have := D.gap S i a z
  split <;> omega

def process : Process ι where
  count := D.hits
  date := D.price
  zero := by intro S; simp [hits,D.empty,tally]
  mono := fun S T h z => Freeze.marginal D.M (D.anti S T h) allItems (D.cut z)
  step := D.increment
  inc := by
    intro S T h i ti
    have si : ¬ S i := fun b => ti (h i b)
    have e := D.drop S i si
    have g := D.drop T i ti
    rw [D.pop S i si] at e
    rw [D.pop T i ti] at g
    have b := NomineeDrift.earlier D.M (D.row i) allItems (D.cut (D.price T i + 1))
      (D.anti (add i S) (add i T) (fun j p => p.imp_right (h j)))
      g e
    rw [← D.pop S i si, ← D.pop T i ti] at b
    exact Nat.le_of_lt_succ ((D.spec S i si _).mp
      (b ((D.spec T i ti _).mpr (Nat.lt_succ_self _))))
  gone := by
    intro S i j a b ne eq
    have c : ¬ add i S j := fun e => e.elim (fun g => ne g.symm) b
    let k := D.price S i
    have l := D.increment S i a k
    have m := D.increment S i a (k+1)
    have r := D.increment (add i S) j c k
    have s := D.increment (add i S) j c (k+1)
    have := D.unit (add j (add i S)) k
    have := D.unit S k
    rw [eq] at r s
    unfold k at *
    simp only [Nat.lt_succ_self, Nat.lt_irrefl, ite_true,ite_false] at l m r s
    omega

end Data
end
end LinearMatroid.NomineeTail
