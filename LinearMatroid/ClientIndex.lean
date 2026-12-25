import LinearMatroid.ClientTree
import LinearMatroid.ComponentFold

namespace LinearMatroid.Runnable.ClientIndex
variable {α β : Type}

/-- Audit one label y at a time, recording its next unread index. -/
def Safe (y H : Nat) (ok : Prop) : Prog α → Nat → (α → Nat → Prop) → Prop
  | .ret a, s, Q => Q a s
  | .ask x d k, s, Q =>
    (x = y → ok ∧ d < H ∧ s = d) ∧
    ∀ b, Safe y H ok (k b) (s + if x = y then 1 else 0) Q

variable {y H s : Nat} {ok : Prop}
theorem bind {t : Prog α} {f : α → Prog β} {P : α → Nat → Prop} {Q : β → Nat → Prop}
    (a : Safe y H ok t s P) (b : ∀ v u, P v u → Safe y H ok (f v) u Q) :
    Safe y H ok (t >>= f) s Q := by
  induction t generalizing s with
  | ret v => exact b v s a
  | ask x d k ih =>
    rw [Safe] at a
    exact And.intro a.1 (fun r => ih r (a.2 r))

theorem ret {a : α} {Q : α → Nat → Prop} (h : Q a s) : Safe y H ok (pure a) s Q := h

abbrev Forced := Nat → Option (List Bool)
abbrev Sides := List Nat × List Nat
abbrev Endpoints := List Sides

def put (f : Forced) (d x : Nat) (a : Sides) : Prog (ForInStep Sides) := do
  if ← treeAsk f x d then
    pure (.yield (a.1,a.2 ++ [x]))
  else pure (.yield (a.1 ++ [x],a.2))

def width (y : Nat) (a : Sides) := a.1.count y + a.2.count y

variable {E : List Nat} {f : Forced} {d : Nat}

theorem weaken {t : Prog α} {P Q : α → Nat → Prop} (a : Safe y H ok t s P)
    (b : ∀ x u, P x u → Q x u) : Safe y H ok t s Q := by
  induction t generalizing s with
  | ret x => exact b x s a
  | ask x d k ih =>
    rw [Safe] at a ⊢
    exact ⟨a.1,fun r => ih r (a.2 r)⟩

theorem partition (L : List Nat) (a : Sides) (lt : d < H)
    (one : L.count y ≤ 1) (start : 0 < L.count y → f y = none → y ∈ E ∧ s = d) :
    Safe y H (y ∈ E ∧ f y = none) (forIn L a (put f d)) s
      (fun z u => width y z = width y a + L.count y ∧
        (f y = none ∨ L.count y = 0 → u = s + L.count y)) := by
  induction L generalizing a s with
  | nil => rw [List.forIn_nil]; apply ret; simp
  | cons x xs ih =>
    rw [List.forIn_cons]
    rw [List.count_cons] at one start
    let step := if x = y then 1 else 0
    have go (a' : Sides) (u : Nat) (w : width y a' = width y a + step)
        (hu : f y = none ∨ step = 0 → u = s + step) :
        Safe y H (y ∈ E ∧ f y = none) (forIn xs a' (put f d)) u
          (fun z v => width y z = width y a + (x::xs).count y ∧
            (f y = none ∨ (x::xs).count y = 0 → v = s + (x::xs).count y)) := by
      have nxt : 0 < xs.count y → f y = none → y ∈ E ∧ u = d := by
        intro h g
        have := start (by omega) g
        specialize hu (.inl g)
        simp only [step, beq_iff_eq] at *
        grind
      have sub := ih a' (by omega) nxt
      apply weaken sub
      intro z v hz
      simp only [List.count_cons,step,beq_iff_eq] at *
      grind
    apply bind (P := fun z u => ∃ a', z = .yield a' ∧ width y a' = width y a + step ∧
      (f y = none ∨ step = 0 → u = s + step))
    · unfold put
      apply bind (P := fun _ u => f y = none ∨ step = 0 → u = s + step)
      · unfold treeAsk
        split
        next hf => apply ret; intro g; simp [step]; grind
        next hf =>
          rw [Safe]
          constructor
          · rintro rfl
            have h := start (by simp) hf
            exact ⟨⟨h.1,hf⟩,lt,h.2⟩
          · exact fun _ _ => rfl
      · intro b u h
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> apply ret <;>
          exact ⟨_,rfl, by simp [width,step,List.count_cons]; omega,h⟩
    · rintro _ u ⟨a',rfl,w,h⟩
      exact go a' u w h

theorem groups {body : List Nat → Endpoints → Prog (ForInStep Endpoints)}
    (L : List (List Nat)) (a : Endpoints)
    (one : L.flatten.count y ≤ 1)
    (start : 0 < L.flatten.count y → f y = none → y ∈ E ∧ s = d)
    (part : ∀ (l : List Nat) (o : Endpoints) (u : Nat), l.count y ≤ 1 →
      (0 < l.count y → f y = none → y ∈ E ∧ u = d) →
      Safe y H (y ∈ E ∧ f y = none) (body l o) u
        (fun _ v => l.count y = 0 → v = u)) :
    Safe y H (y ∈ E ∧ f y = none) (forIn L a body) s
      (fun _ v => L.flatten.count y = 0 → v = s) := by
  induction L generalizing a s with
  | nil => rw [List.forIn_nil]; apply ret; simp
  | cons l ls ih =>
    simp only [List.flatten_cons,List.count_append] at *
    rw [List.forIn_cons]
    apply bind (part l a s (by omega) (fun h => start (by omega)))
    rintro (_|o) u h
    · apply ret; intro; apply h; omega
    · have hh : 0 < ls.flatten.count y → f y = none → y ∈ E ∧ u = d := by
        intro pos g
        rw [h (by omega)]
        exact start (by omega) g
      have recu := ih o (by omega) hh
      apply weaken recu
      intro _ v z hz
      rw [z (by omega), h (by omega)]

theorem client (r : List Nat → Nat) (fuel : Nat) (C L : List Nat)
    (le : d ≤ H) (one : L.count y ≤ 1)
    (start : 0 < L.count y → f y = none → y ∈ E ∧ s = d) :
    Safe y H (y ∈ E ∧ f y = none) (clientM r H (treeAsk f) fuel C L d) s
      (fun _ v => L.count y = 0 → v = s) := by
  induction fuel generalizing C L d s with
  | zero => rw [clientM]; apply ret; simp
  | succ fuel ih =>
    have perm := (ComponentFold.components_perm r C L).count_eq y
    rw [clientM]
    apply bind (P := fun _ v => (components r C L).flatten.count y = 0 → v = s)
    case b => intro _ u hu; apply ret; intro z; exact hu (perm.trans z)
    apply groups _ _ (by omega) (fun h => start (by omega))
    intro l o u hl hu
    dsimp only
    split
    · apply ret; simp
    next stop =>
      have lt : d < H := by simp at stop; omega
      apply bind (partition (y := y) (f := f) l ([],[]) lt hl hu)
      intro z v hz
      simp only [width,List.count_nil,Nat.zero_add] at hz
      have left := ih C z.1 (d := d+1) (s := v) lt (by omega)
        (by intro pos g; obtain ⟨a,b⟩ := hu (by omega) g; have := hz.2 (.inl g); exact ⟨a, by omega⟩)
      have right (w : Nat) (o' : Endpoints) (same : z.1.count y = 0 → w = v) :
          Safe y H (y ∈ E ∧ f y = none)
            (if (!z.2.isEmpty) = true then do
              let res ← clientM r H (treeAsk f) fuel (z.1 ++ C) z.2 (d+1)
              pure (ForInStep.yield (o' ++ res)) else pure (ForInStep.yield o'))
            w (fun _ u' => l.count y = 0 → u' = u) := by
        have done : l.count y = 0 → w = u := by
          intro zero
          have := hz.2 (.inr zero)
          rw [same (by omega)]
          omega
        split
        · apply bind (ih (z.1 ++ C) z.2 (d := d+1) (s := w) lt (by omega) ?_)
          · intro _ t a; apply ret; intro zero; exact (a (by omega)).trans (done zero)
          · intro pos g
            obtain ⟨a,b⟩ := hu (by omega) g
            have := hz.2 (.inl g)
            rw [same (by omega)]
            exact ⟨a,by omega⟩
        · exact ret done
      split
      · apply bind left
        intro a w same
        exact right w (o ++ a) same
      · exact right v o (fun _ => rfl)

theorem follow {t u : Prog α} {p : Script} {Q : α → Nat → Prop}
    (node : AtNode t p u) (safe : Safe y H ok t s Q) :
    Safe y H ok u (s + (p.bits y).length) Q := by
  induction node generalizing s with
  | here => simpa [Script.bits] using safe
  | down x d b _ ih =>
    rw [Safe] at safe
    specialize ih (safe.2 b)
    by_cases h : x = y
    · simpa [Script.bits,h,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih
    · simpa [Script.bits,h] using ih

theorem short {t : Prog α} {p : Script} {Q : α → Nat → Prop}
    (mem : p ∈ scripts t) (safe : Safe y H ok t s Q) (le : s ≤ H) :
    s + (p.bits y).length ≤ H := by
  induction t generalizing p s with
  | ret =>
    simp [scripts] at mem
    simp [mem,Script.bits,le]
  | ask x d k ih =>
    obtain ⟨b,z,h,rfl⟩ := (mem_ask _ _ _ _).mp mem
    rw [Safe] at safe
    have st : s + (if x = y then 1 else 0) ≤ H := by
      split
      next he => have := safe.1 he; omega
      next => omega
    have sub := ih b h (safe.2 b) st
    by_cases e : x = y <;> simp [Script.bits,e] at sub ⊢ <;> omega

abbrev tree (r : List Nat → Nat) (E : List Nat) (f : Forced) (H : Nat) :=
  clientM r H (treeAsk f) (H+1) [] E 0

variable (r : List Nat → Nat) (E : List Nat) (f : Forced) (H : Nat)

theorem root (nd : E.Nodup) (x : Nat) :
    Safe x H (x ∈ E ∧ f x = none) (tree r E f H) 0
      (fun _ v => E.count x = 0 → v = 0) := by
  apply client r _ _ _ (Nat.zero_le _)
  · rw [nd.count]; split <;> omega
  · exact fun pos _ => ⟨List.count_pos_iff.mp pos,rfl⟩

theorem sequential (nd : E.Nodup) : Sequential (tree r E f H) E H := by
  intro p x d k node
  have a := follow node (root r E f H nd x)
  rw [Safe] at a
  obtain ⟨⟨mem,_⟩,lt,e⟩ := a.1 rfl
  exact ⟨mem,lt,by simpa using e⟩

abbrev candidates := (scripts (tree r E f H)).map (Script.candidate (2^E.length))

theorem candidate_short (nd : E.Nodup) :
    ∀ c ∈ candidates r E f H, ∀ x, (c.word x).length ≤ H := by
  intro c hc x
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp hc
  rw [Script.word]
  simpa using short h (root r E f H nd x) (Nat.zero_le _)

def truth (R : Nat → List Bool) :=
  (actual R (tree r E f H)).candidate (2^E.length)

theorem candidate_true (nd : E.Nodup) (R : Nat → List Bool)
    (size : ∀ x ∈ E, (R x).length = H) :
    truth r E f H R ∈ candidates r E f H ∧ ∀ x, (truth r E f H R).word x <+: R x := by
  refine ⟨List.mem_map.mpr ⟨_,actual_mem R _,rfl⟩,?_⟩
  intro x
  rw [truth,Script.word]
  exact true_prefix (sequential r E f H nd) R size x

/-- At a cache miss public agreement forces every positive-mass
candidate to extend the cached prefix. -/
theorem live (nd : E.Nodup) {p : Script} {x d : Nat}
    {k : Bool → Prog Endpoints} (node : AtNode (tree r E f H) p (.ask x d k))
    (a : Discount.St Cand) (miss : (a.cache x).length ≤ d)
    (cached : p.bits x <+: a.cache x)
    (agrees : ∀ c ∈ candidates r E f H, 0 < a.wt c → p.map Prod.snd <+: c.ans) :
    x ∈ E ∧ f x = none ∧
      ∀ c ∈ candidates r E f H, 0 < a.wt c → Discount.Strict (a.cache x) (c.word x) := by
  have safe := follow node (root r E f H nd x)
  rw [Safe] at safe
  obtain ⟨⟨mem,free⟩,_,eq⟩ := safe.1 rfl
  refine ⟨mem,free,?_⟩
  have e : p.bits x = a.cache x := by
    obtain ⟨tail,h⟩ := cached
    rw [← h,List.length_append] at miss
    have empty : tail = [] := List.length_eq_zero_iff.mp (by omega)
    rw [← h, empty, List.append_nil]
  rw [← e]
  exact fun c hc pos => continuation node c hc (agrees c hc pos)

/-- Specialise the abstract discount bound to the executable client. -/
theorem budget (nd : E.Nodup) (R : Nat → List Bool)
    (size : ∀ x ∈ E, (R x).length = H) (B : Nat)
    (count : (scripts (tree r E f H)).length ≤ 2^B)
    (s : Discount.St Cand) (m : Nat)
    (run : Discount.Reach (candidates r E f H) Cand.word R H E (truth r E f H R)
      ⟨fun _ => 2^E.length, fun x => (f x).getD []⟩ s m) :
    2*(m/5) ≤ B + E.length := by
  obtain ⟨mem,pr⟩ := candidate_true r E f H nd R size
  apply Discount.unit_bound _ _ _ _ _ _ _ _ mem pr (candidate_short r E f H nd) _ _ _ run
  simpa [candidates] using count

end LinearMatroid.Runnable.ClientIndex
