import LinearMatroid.Certified
import LinearMatroid.Discount

/-!
An executable form of the algorithm of SPLIT_CODE.md.

Anchors are sorted, the client requests successive bits of each label's
rank among the anchors and stops a label when its component is small,
and the discount simulator answers those requests from interval tests.
The candidate transcripts are enumerated exhaustively, so this runs
only at small sizes.

Correctness does not rest on any of that. The program is run through
the certificate checker of `Certified.lean`, with witnesses read off
the log of comparisons: `splitSolve_correct` holds whatever the
program does. The simulator is the machine of `Discount.lean`, whose
bound is proved there under its stated premises; no comparison bound
is proved for the whole program.
-/
namespace LinearMatroid.Runnable

/-- A comparison program with a result. -/
inductive Prog (α : Type) where
  | ret : α → Prog α
  | ask : Nat → Nat → (Bool → Prog α) → Prog α

def Prog.bind {α β : Type} : Prog α → (α → Prog β) → Prog β
  | .ret a, f => f a
  | .ask a b k, f => .ask a b (fun res => (k res).bind f)

instance : Monad Prog where
  pure := .ret
  bind := Prog.bind

def Prog.toStrat : Prog (Nat → Bool) → Strat
  | .ret bit => .done bit (fun _ => [])
  | .ask a b k => .ask a b (fun res => (k res).toStrat)

/-- Is `a` cheaper than `b`? One comparison. -/
def less (a b : Nat) : Prog Bool := .ask a b .ret

/-- Witnesses read off the log: everything known dearer for a claimed
winner, everything known cheaper for a claimed loser. -/
def logWit (facts : List Fact) (E : List Nat) (bit : Nat → Bool) (x : Nat) : List Nat :=
  if bit x then E.filter (fun z => knows facts x z) else E.filter (fun y => knows facts y x)

def certifiedLog (r : List Nat → Nat) (lt : Nat → Nat → Bool) (pick : List Nat → Nat)
    (E : List Nat) (s : Strat) : List Nat × Nat :=
  let out := exec lt s [] 0
  if E.all (fun x => checkOne r out.2.2.1 E out.1 (logWit out.2.2.1 E out.1) x) then
    (E.filter out.1, out.2.2.2)
  else
    let f := run r lt pick E
    (f.1, out.2.2.2 + f.2)

variable {r : List Nat → Nat} {w : Nat → Nat}

theorem certifiedLog_correct (law : Lawful r) {lt : Nat → Nat → Bool}
    (ord : ∀ x y, lt x y = decide (w x < w y)) (inj : ∀ a b, w a = w b → a = b)
    (pick : List Nat → Nat) (E : List Nat) (nd : E.Nodup) (s : Strat) (x : Nat) :
    x ∈ (certifiedLog r lt pick E s).1 ↔ (x ∈ E ∧ Wins r w [] E x) := by
  unfold certifiedLog
  have snd := exec_sound ord inj s [] 0 (fun f hf => by simp at hf)
  generalize exec lt s [] 0 = out at snd
  by_cases c : (E.all fun x =>
      checkOne r out.2.2.1 E out.1 (logWit out.2.2.1 E out.1) x) = true
  · simp only [c, ite_true, List.mem_filter]
    have hall := List.all_eq_true.mp c
    constructor
    · rintro ⟨hx, hb⟩
      have := hall x hx
      simp only [checkOne, hb, ite_true] at this
      exact ⟨hx, win_sound law snd this⟩
    · rintro ⟨hx, hw⟩
      refine ⟨hx, ?_⟩
      by_cases hb : out.1 x = true
      · exact hb
      · have := hall x hx
        simp only [checkOne, hb] at this
        exact absurd hw (lose_sound law snd this)
  · simp only [c]
    exact run_correct law ord pick E nd (fun a _ b _ => inj a b) x

/-! ### The client -/

/-- Components of `(M / C) | live`, each ascending, ordered by least label. -/
def components (r : List Nat → Nat) (C live : List Nat) : List (List Nat) :=
  let basis := live.foldl
    (fun b x => if r (b ++ C) < r (x :: (b ++ C)) then b ++ [x] else b) []
  let full := r (basis ++ C)
  let outside := live.filter (fun y => !basis.contains y)
  let edges := outside.flatMap (fun y =>
    (basis.filter (fun x => r (y :: (basis.filter (· != x) ++ C)) == full)).map
      (fun x => (x, y)))
  let groups := edges.foldl (fun gs e =>
    let ga := gs.filter (fun g => g.contains e.1 || g.contains e.2)
    let rest := gs.filter (fun g => !(g.contains e.1 || g.contains e.2))
    ga.flatten :: rest) (live.map (fun x => [x]))
  let sorted := groups.map (fun g => g.mergeSort (· ≤ ·))
  sorted.mergeSort (fun a b => a.headD 0 ≤ b.headD 0)

/-- The client of SPLIT_CODE, over any monad that answers bit requests.
Returns the terminal sets with their contracted sets. -/
def clientM {m : Type → Type} [Monad m] (r : List Nat → Nat) (H : Nat)
    (ask : Nat → Nat → m Bool) :
    Nat → List Nat → List Nat → Nat → m (List (List Nat × List Nat))
  | 0, C, live, _ => pure [(C, live)]
  | fuel + 1, C, live, d => do
    let mut out := []
    for comp in components r C live do
      if d == H || comp.length ≤ H then
        out := out ++ [(C, comp)]
      else
        let mut zero := []
        let mut one := []
        for x in comp do
          if (← ask x d) then one := one ++ [x] else zero := zero ++ [x]
        if !zero.isEmpty then
          out := out ++ (← clientM r H ask fuel C zero (d + 1))
        if !one.isEmpty then
          out := out ++ (← clientM r H ask fuel (zero ++ C) one (d + 1))
    return out

/-! ### Candidate transcripts -/

structure Cand where
  ans : List Bool
  words : List (Nat × List Bool)
  wt : Nat

def Cand.word (c : Cand) (x : Nat) : List Bool := (c.words.lookup x).getD []

abbrev Replay := ExceptT Unit (StateM (List Bool × List (Nat × Nat)))

def replayAsk (forced : Nat → Option (List Bool)) (x d : Nat) : Replay Bool := do
  match forced x with
  | some wd => pure (wd.getD d false)
  | none =>
    let st ← get
    match st.1 with
    | [] => throw ()
    | b :: t =>
      set (t, st.2 ++ [(x, d)])
      pure b

def addBit (words : List (Nat × List Bool)) (x : Nat) (b : Bool) : List (Nat × List Bool) :=
  if words.any (fun p => p.1 == x) then
    words.map (fun p => if p.1 == x then (p.1, p.2 ++ [b]) else p)
  else (x, [b]) :: words

/-- Reify the client once. At this layer an ask node carries a label
and a bit index. Public anchor bits introduce no nodes. -/
def treeAsk (forced : Nat → Option (List Bool)) (x d : Nat) : Prog Bool :=
  match forced x with
  | some wd => .ret (wd.getD d false)
  | none => .ask x d .ret

abbrev Script := List ((Nat × Nat) × Bool)

def scripts {α : Type} : Prog α → List Script
  | .ret _ => [[]]
  | .ask x d k =>
    (scripts (k false)).map (((x,d),false) :: ·) ++
    (scripts (k true)).map (((x,d),true) :: ·)

def Script.candidate (unit : Nat) (t : Script) : Cand :=
  { ans := t.map Prod.snd
    words := t.foldl (fun ws q => addBit ws q.1.1 q.2) []
    wt := unit }

/-- Interpret precisely the tree whose paths supplied the candidates. -/
def play {α : Type} {m : Type → Type} [Monad m] (answer : Nat → Nat → m Bool) :
    Prog α → m α
  | .ret a => pure a
  | .ask x d k => do
    let b ← answer x d
    play answer (k b)

/-! ### The discount simulator

The weights and caches are a state of the machine of `Discount.lean`,
and every uncached request is one `Discount.stepWith`.  The outcome of
the interval test is bought with at most two comparisons, and on a miss
one more comparison buys the requested bit. -/

structure Sim where
  st : Discount.St Cand
  answered : Nat

def bitsValue (bits : List Bool) : Nat := bits.foldl (fun v b => 2 * v + (if b then 1 else 0)) 0

/-- The `H` binary digits of `value`, most significant first
(for `value < 2 ^ H`). -/
def wordBits (value : Nat) : Nat → List Bool
  | 0 => []
  | H + 1 =>
    if 2 ^ H ≤ value then true :: wordBits (value - 2 ^ H) H
    else false :: wordBits value H

/-- Is the rank of `x` among the anchors at least `j`? -/
def atLeast (anchors : List Nat) (x j : Nat) : Prog Bool :=
  if j == 0 then pure true
  else if anchors.length < j then pure false
  else do
    let l ← less x (anchors.getD (j - 1) 0)
    pure (!l)

/-- Is the rank of `x` among the anchors in `[low, hi)`?  At most two
comparisons. -/
def hitTest (anchors : List Nat) (x low hi : Nat) : Prog Bool :=
  atLeast anchors x low >>= fun c1 =>
  if c1 then atLeast anchors x hi >>= fun c2 => pure (!c2) else pure false

/-- An uncached request: one step of the machine.  At most two
comparisons decide the test, and on a miss one more buys a bit. -/
def refine (ts : List Cand) (anchors : List Nat) (H : Nat) (s : Sim) (x : Nat) : Prog Sim :=
  hitTest anchors x
    (bitsValue (Discount.target ts Cand.word H s.st x)
      * 2 ^ (H - (Discount.target ts Cand.word H s.st x).length))
    (bitsValue (Discount.target ts Cand.word H s.st x)
      * 2 ^ (H - (Discount.target ts Cand.word H s.st x).length)
      + 2 ^ (H - (Discount.target ts Cand.word H s.st x).length)) >>= fun hit =>
  if hit then
    pure { s with st := Discount.stepWith ts Cand.word H true s.st x false }
  else
    atLeast anchors x (bitsValue (s.st.cache x) * 2 ^ (H - (s.st.cache x).length)
      + 2 ^ (H - (s.st.cache x).length - 1)) >>= fun b =>
    pure { s with st := Discount.stepWith ts Cand.word H false s.st x b }

/-- Answer bit `d` of `x` from the cache and drop the candidates that
contradict it.  No comparisons. -/
def pubSim (forced : Nat → Option (List Bool)) (s : Sim) (x d : Nat) : Bool × Sim :=
  let bit := (s.st.cache x).getD d false
  match forced x with
  | some _ => (bit, s)
  | none =>
    (bit, { st := { s.st with
                    wt := fun c => if c.ans.getD s.answered (!bit) == bit then s.st.wt c else 0 },
            answered := s.answered + 1 })

/-- Make sure the cache of `x` holds bit `d`. -/
def stage (ts : List Cand) (anchors : List Nat) (H : Nat) (s : Sim) (x d : Nat) : Prog Sim :=
  if (s.st.cache x).length ≤ d then refine ts anchors H s x else pure s

def simAskP (ts : List Cand) (anchors : List Nat) (H : Nat)
    (forced : Nat → Option (List Bool)) (s : Sim) (x d : Nat) : Prog (Bool × Sim) :=
  stage ts anchors H s x d >>= fun s1 => pure (pubSim forced s1 x d)

/-- The simulator as a state transformer: `simAskP` on the current state. -/
def simAsk (ts : List Cand) (anchors : List Nat) (H : Nat)
    (forced : Nat → Option (List Bool)) (x d : Nat) : StateT Sim Prog Bool :=
  fun s => simAskP ts anchors H forced s x d

/-! ### Sorting and the whole program -/

def mergeM : Nat → List Nat → List Nat → Prog (List Nat)
  | 0, a, b => pure (a ++ b)
  | _ + 1, [], b => pure b
  | _ + 1, a, [] => pure a
  | fuel + 1, x :: a, y :: b => do
    if (← less y x) then
      let t ← mergeM fuel (x :: a) b
      pure (y :: t)
    else
      let t ← mergeM fuel a (y :: b)
      pure (x :: t)

def sortM : Nat → List Nat → Prog (List Nat)
  | 0, xs => pure xs
  | fuel + 1, xs =>
    if xs.length ≤ 1 then pure xs else do
      let half := xs.length / 2
      let a ← sortM fuel (xs.take half)
      let b ← sortM fuel (xs.drop half)
      mergeM (a.length + b.length) a b

def heightOf (k : Nat) : Nat := (List.range (k + 2)).find? (fun h => k + 1 ≤ 2 ^ h) |>.getD 0

def splitProg (r : List Nat → Nat) (E sample : List Nat) : Prog (Nat → Bool) := do
  let anchors ← sortM sample.length sample
  let k := anchors.length
  let H := heightOf k
  let forced := fun x => (anchors.idxOf? x).map (fun j => wordBits (j + 1) H)
  let tree := clientM r H (treeAsk forced) (H + 1) [] E 0
  let cands := (scripts tree).map (Script.candidate (2 ^ E.length))
  let init : Sim :=
    { st := { wt := fun _ => 2 ^ E.length, cache := fun x => (forced x).getD [] }, answered := 0 }
  let res ← (play (simAsk cands anchors H forced) tree).run init
  let mut winners : List Nat := []
  for term in res.1 do
    let order ← sortM term.2.length term.2
    let mut chosen := term.1
    for x in order do
      if r chosen < r (x :: chosen) then
        chosen := x :: chosen
        winners := x :: winners
  let final := winners
  return (fun x => final.contains x)

/-- Run the split-code algorithm with the given sample of anchors and
check its answer against its own comparison log. -/
def splitSolve (r : List Nat → Nat) (lt : Nat → Nat → Bool) (pick : List Nat → Nat)
    (E sample : List Nat) : List Nat × Nat :=
  certifiedLog r lt pick E (splitProg r E sample).toStrat

/-- The answer is the greedy optimum for every sample. -/
theorem splitSolve_correct (law : Lawful r) {lt : Nat → Nat → Bool}
    (ord : ∀ x y, lt x y = decide (w x < w y)) (inj : ∀ a b, w a = w b → a = b)
    (pick : List Nat → Nat) (E sample : List Nat) (nd : E.Nodup) (x : Nat) :
    x ∈ (splitSolve r lt pick E sample).1 ↔ (x ∈ E ∧ Wins r w [] E x) :=
  certifiedLog_correct law ord inj pick E nd _ x

end LinearMatroid.Runnable
