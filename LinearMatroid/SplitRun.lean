import LinearMatroid.Certified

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
program does. No comparison bound is proved here.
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

partial def enumerate (r : List Nat → Nat) (H : Nat) (forced : Nat → Option (List Bool))
    (E : List Nat) (unit : Nat) (stack : List (List Bool)) (acc : List Cand) : List Cand :=
  match stack with
  | [] => acc
  | p :: rest =>
    let res := ((clientM r H (replayAsk forced) (H + 1) [] E 0).run).run (p, [])
    match res with
    | (.error _, _) => enumerate r H forced E unit ((p ++ [false]) :: (p ++ [true]) :: rest) acc
    | (.ok _, st) =>
      let words := (st.2.zip p).foldl (fun ws q => addBit ws q.1.1 q.2) []
      enumerate r H forced E unit rest ({ ans := p, words := words, wt := unit } :: acc)

/-! ### The discount simulator -/

structure Sim where
  cands : List Cand
  cache : List (Nat × List Bool)
  answered : Nat

def Sim.cached (s : Sim) (x : Nat) : List Bool := (s.cache.lookup x).getD []

def setCache (cache : List (Nat × List Bool)) (x : Nat) (v : List Bool) :
    List (Nat × List Bool) :=
  (x, v) :: cache.filter (fun p => p.1 != x)

/-- Weight of candidates whose word for `x` ends at or below `node`
(strictly below when `strict`). -/
def mass (cands : List Cand) (x : Nat) (node : List Bool) (strict : Bool) : Nat :=
  cands.foldl (fun acc c =>
    let wd := c.word x
    if node.isPrefixOf wd && (node.length < wd.length || !strict) then acc + c.wt else acc) 0

def walk (cands : List Cand) (x total : Nat) : Nat → List Bool → List Bool
  | 0, u => u
  | fuel + 1, u =>
    if total < 2 * mass cands x u true then
      let m0 := mass cands x (u ++ [false]) false
      let m1 := mass cands x (u ++ [true]) false
      walk cands x total fuel (if m0 < m1 then u ++ [true] else u ++ [false])
    else u

def bitsValue (bits : List Bool) : Nat := bits.foldl (fun v b => 2 * v + (if b then 1 else 0)) 0

def wordBits (value H : Nat) : List Bool :=
  (List.range H).map (fun i => (value / 2 ^ (H - 1 - i)) % 2 == 1)

/-- Is the rank of `x` among the anchors at least `j`? -/
def atLeast (anchors : List Nat) (x j : Nat) : Prog Bool :=
  if j == 0 then pure true
  else if anchors.length < j then pure false
  else do
    let l ← less x (anchors.getD (j - 1) 0)
    pure (!l)

def simAsk (anchors : List Nat) (H : Nat) (forced : Nat → Option (List Bool))
    (x d : Nat) : StateT Sim Prog Bool := do
  let s ← get
  let v := s.cached x
  if v.length ≤ d then
    let total := s.cands.foldl (fun acc c => acc + c.wt) 0
    let q := walk s.cands x total (H + 1) v
    let pad := H - q.length
    let low := bitsValue q * 2 ^ pad
    let high := low + 2 ^ pad - 1
    let c1 ← (atLeast anchors x low : Prog Bool)
    let hit ← (if c1 then (do
        let c2 ← atLeast anchors x (high + 1)
        pure (!c2)) else pure false : Prog Bool)
    if hit && v.length < q.length then
      let kept := s.cands.filterMap (fun c =>
        let wd := c.word x
        if q.isPrefixOf wd && q.length < wd.length then some c
        else if wd.isPrefixOf q && v.length < wd.length then some { c with wt := c.wt / 2 }
        else none)
      set { s with cands := kept, cache := setCache s.cache x q }
    else
      let kept := if v.length < q.length then
        s.cands.filter (fun c => !q.isPrefixOf (c.word x)) else s.cands
      let lowV := bitsValue v * 2 ^ (H - v.length)
      let mid := lowV + 2 ^ (H - v.length - 1)
      let b ← (atLeast anchors x mid : Prog Bool)
      set { s with cands := kept, cache := setCache s.cache x (v ++ [b]) }
  let s ← get
  let bit := (s.cached x).getD d false
  match forced x with
  | some _ => pure bit
  | none =>
    let i := s.answered
    set { s with
      cands := s.cands.filter (fun c => c.ans.getD i (!bit) == bit),
      answered := i + 1 }
    pure bit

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
  let cands := enumerate r H forced E (2 ^ E.length) [[]] []
  let cache := anchors.filterMap (fun a => (forced a).map (fun wd => (a, wd)))
  let init : Sim := { cands := cands, cache := cache, answered := 0 }
  let res ← (clientM r H (simAsk anchors H forced) (H + 1) [] E 0).run init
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
