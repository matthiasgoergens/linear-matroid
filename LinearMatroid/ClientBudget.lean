import LinearMatroid.ClientIndex
import LinearMatroid.SplitSort

namespace LinearMatroid.Runnable.ClientIndex
open Discount
abbrev Words := Nat → List Bool
abbrev State := Discount.St Cand

def initial (E : List Nat) (f : Forced) : State :=
  ⟨fun _ => 2^E.length, fun x => (f x).getD []⟩

def bit (R : Words) (x d : Nat) := (R x).getD d false

def charge (s : State) (x d : Nat) := if (s.cache x).length ≤ d then 1 else 0

def buy (ts : List Cand) (R : Words) (H : Nat) (s : State) (x d : Nat) : State :=
  if (s.cache x).length ≤ d then step ts Cand.word R H s x (bit R x d) else s

def publish (s : State) (i : Nat) (b : Bool) : State :=
  { s with wt := fun c => if c.ans.getD i (!b) == b then s.wt c else 0 }

variable {r : List Nat → Nat} {E : List Nat} {f : Forced} {H : Nat} {R : Words}
    {p : Script} {s : State} {m x d : Nat}

structure Valid (r : List Nat → Nat) (E : List Nat) (f : Forced) (H : Nat) (R : Words)
    (p : Script) (s : State) (m : Nat) : Prop where
  run : Reach (candidates r E f H) Cand.word R H E (truth r E f H R) (initial E f) s m
  cached : ∀ y, p.bits y <+: s.cache y
  correct : ∀ y, f y = none → s.cache y <+: R y
  agree : ∀ c ∈ candidates r E f H, 0 < s.wt c → p.map Prod.snd <+: c.ans

theorem start : Valid r E f H R [] (initial E f) 0 := by
  exact ⟨.init, by simp [Script.bits], by intro y h; simp [initial,h], by simp⟩

theorem positive (nd : E.Nodup) (size : ∀ y ∈ E, (R y).length = H)
    (v : Valid r E f H R p s m) : 0 < tot s.wt (candidates r E f H) := by
  obtain ⟨ht,tr⟩ := candidate_true r E f H nd R size
  have z := (invariant _ _ _ _ _ _ ht tr (candidate_short r E f H nd) _ _ _ v.run).2
  apply Nat.lt_of_lt_of_le _ (mem_le _ _ _ ht)
  apply Nat.lt_of_lt_of_le _ z
  apply Nat.div_pos
  · exact Nat.pow_le_pow_right (by decide) (cov_le _ _ _ _)
  · exact Nat.two_pow_pos _

theorem extend_bit {a b : List Bool} (pr : a <+: b) (len : a.length = d)
    (lt : d < b.length) : a ++ [b.getD d false] <+: b := by
  have e := List.prefix_iff_eq_take.mp pr
  rw [len] at e
  have h := List.take_prefix (d+1) b
  rw [List.take_succ_eq_append_getElem lt] at h
  simpa [e,lt] using h

theorem publish_next {a b : List Bool} {v : Bool} (pr : a <+: b)
    (eq : b.getD a.length (!v) = v) : a ++ [v] <+: b := by
  have lt : a.length < b.length := by
    have h := pr.length_le
    by_cases e : a.length = b.length
    · simp [e] at eq
    · omega
  have same : b.getD a.length false = v := by simpa [lt] using eq
  rw [← same]
  exact extend_bit pr rfl lt

theorem advance (nd : E.Nodup) (size : ∀ y ∈ E, (R y).length = H)
    (v : Valid r E f H R p s m) {k : Bool → Prog Endpoints}
    (node : AtNode (tree r E f H) p (.ask x d k)) :
    let a := buy (candidates r E f H) R H s x d
    Reach (candidates r E f H) Cand.word R H E (truth r E f H R) (initial E f)
      a (m + charge s x d) ∧
    (∀ y, s.cache y <+: a.cache y) ∧
    (∀ y, f y = none → a.cache y <+: R y) ∧
    d < (a.cache x).length ∧ (∀ c, a.wt c ≤ s.wt c) := by
  unfold buy charge
  split
  next miss =>
    obtain ⟨mem,free,cont⟩ := live r E f H nd node s miss (v.cached x) v.agree
    have short := fun c hc => candidate_short r E f H nd c hc x
    refine ⟨.ask x _ v.run mem cont, grow _ _ _ _ _ _ _ short, ?_, ?_, step_le _ _ _ _ _ _ _⟩
    · intro y fy
      have seq := sequential r E f H nd _ _ _ _ node
      have t := (v.cached x).length_le
      have len : (s.cache x).length = d := by omega
      have lt : d < (R x).length := by rw [size x mem]; exact seq.2.1
      unfold step
      split <;> simp only [setAt] <;> split
      · subst y; assumption
      · exact v.correct y fy
      · subst y; exact extend_bit (v.correct x free) len lt
      · exact v.correct y fy
    · have all : strictBelow (candidates r E f H) Cand.word s.wt x (s.cache x) =
          tot s.wt (candidates r E f H) := by
        apply tot_congr
        intro c hc
        by_cases z : s.wt c = 0
        · simp [z]
        · simp [cont c hc (by omega)]
      have seq := sequential r E f H nd _ _ _ _ node
      have t := (v.cached x).length_le
      have pos := positive nd size v
      have deeper := (walk_spec _ _ s.wt x (tot s.wt (candidates r E f H)) H short H
        (s.cache x) (by omega)).2.2 (by rw [all]; omega)
      unfold step
      split <;> simp only [setAt,↓reduceIte,List.length_append,List.length_cons,List.length_nil,target] <;> omega
  next covered =>
    exact ⟨v.run, fun _ => List.prefix_refl _, v.correct, Nat.lt_of_not_le covered,
      fun _ => Nat.le_refl _⟩

theorem publish_valid (nd : E.Nodup) (size : ∀ y ∈ E, (R y).length = H)
    (v : Valid r E f H R p s m) {k : Bool → Prog Endpoints}
    (node : AtNode (tree r E f H) p (.ask x d k))
    (path : actual R (tree r E f H) = p ++ actual R (.ask x d k)) :
    Valid r E f H R (p ++ [((x,d),bit R x d)])
      (publish (buy (candidates r E f H) R H s x d) p.length (bit R x d))
      (m + charge s x d) := by
  obtain ⟨run,grow,correct,lt,le⟩ := advance nd size v node
  let a := buy (candidates r E f H) R H s x d
  let b := bit R x d
  have free := follow node (root r E f H nd x)
  rw [Safe] at free
  obtain ⟨⟨_,fx⟩,_,index⟩ := free.1 rfl
  have ans : (truth r E f H R).ans.getD p.length (!b) = b := by
    change ((actual R (tree r E f H)).map Prod.snd).getD _ _ = _
    rw [path,actual,List.map_append,List.map_cons]
    simp [List.getD_eq_getElem?_getD, b,bit]
  constructor
  · apply Reach.filter _ run
    · intro c
      split <;> omega
    · simp only [show bit R x d = b from rfl,ans,beq_self_eq_true, ↓reduceIte]
  · intro y
    rw [Script.append]
    change _ <+: a.cache y
    have pr := (v.cached y).trans (grow y)
    by_cases e : x = y
    · subst y
      have eq : (p.bits x).length = d := by omega
      have len : d < (a.cache x).length := lt
      have sub : a.cache x <+: R x := correct x fx
      have be : (a.cache x).getD d false = bit R x d := by
        have hl := Nat.lt_of_lt_of_le len sub.length_le
        simp [len,hl,bit,sub.getElem len]
      have h := extend_bit pr eq len
      change _ ++ [(a.cache x).getD d false] <+: a.cache x at h
      rw [be] at h
      simpa [Script.bits] using h
    · simpa [Script.bits,e] using pr
  · exact correct
  · intro c hc pos
    change 0 < (if c.ans.getD p.length (!b) == b then a.wt c else 0) at pos
    split at pos
    next hit =>
      have h := v.agree c hc (Nat.lt_of_lt_of_le pos (le c))
      rw [List.map_append]
      apply publish_next h
      rw [List.length_map]; exact beq_iff_eq.mp hit
    next => omega

def Response (lt : Nat → Nat → Bool) (ts : List Cand) (R : Words) (H : Nat)
    (ask : Nat → Nat → StateT Sim Prog Bool) (s : State) (i x d : Nat) :=
  let test := (ask x d).run ⟨s,i⟩
  test.val lt = (bit R x d, ⟨publish (buy ts R H s x d) i (bit R x d),i+1⟩) ∧
  test.cost lt ≤ 3 * charge s x d

theorem cost_play (lt : Nat → Nat → Bool) (ask : Nat → Nat → StateT Sim Prog Bool)
    (k : Bool → Prog Endpoints) (state : Sim) :
    ((play ask (.ask x d k)).run state).cost lt =
      ((ask x d).run state).cost lt +
      ((play ask (k (((ask x d).run state).val lt).1)).run (((ask x d).run state).val lt).2).cost lt := by
  rw [play]
  exact cost_bind lt ((ask x d).run state) (fun pair => (play ask (k pair.1)).run pair.2)

/-- Interface for the comparison implementation of one request. -/
def Answers (r : List Nat → Nat) (E : List Nat) (f : Forced) (H : Nat)
    (R : Words) (lt : Nat → Nat → Bool) (ask : Nat → Nat → StateT Sim Prog Bool) :=
  ∀ (s : State) (i x d : Nat), x ∈ E → f x = none → d < H →
    s.cache x <+: R x → d ≤ (s.cache x).length →
    ((s.cache x).length ≤ d → d < (target (candidates r E f H) Cand.word H s x).length) →
    Response lt (candidates r E f H) R H ask s i x d

theorem valid_response (nd : E.Nodup) (size : ∀ y ∈ E, (R y).length = H)
    {lt : Nat → Nat → Bool} {ask : Nat → Nat → StateT Sim Prog Bool}
    (answers : Answers r E f H R lt ask) {k : Bool → Prog Endpoints}
    {q : Script} {a : State} {j : Nat}
    (node : AtNode (tree r E f H) q (.ask x d k))
    (v : Valid r E f H R q a j) :
    Response lt (candidates r E f H) R H ask a q.length x d := by
  have h := follow node (root r E f H nd x)
  rw [Safe] at h
  obtain ⟨⟨mem,free⟩,small,eq⟩ := h.1 rfl
  have len := (v.cached x).length_le
  exact answers a q.length x d mem free small (v.correct x free) (by omega)
    (fun miss => by
      obtain ⟨_,_,cont⟩ := live r E f H nd node a miss (v.cached x) v.agree
      have t := (target_spec (candidates r E f H) Cand.word H a x
        (fun c hc => candidate_short r E f H nd c hc x) cont (positive nd size v)
        (by omega)).2.1
      omega)

theorem play_budget (nd : E.Nodup) (size : ∀ y ∈ E, (R y).length = H)
    (B : Nat) (count : (scripts (tree r E f H)).length ≤ 2^B)
    {lt : Nat → Nat → Bool} {ask : Nat → Nat → StateT Sim Prog Bool}
    (answers : Answers r E f H R lt ask) :
    2 * (((play ask (tree r E f H)).run ⟨initial E f,0⟩).cost lt) ≤
      15*(B+E.length) + 24 := by
  have aux (t : Prog Endpoints) (q : Script) (a : State) (j : Nat)
      (node : AtNode (tree r E f H) q t)
      (path : actual R (tree r E f H) = q ++ actual R t)
      (v : Valid r E f H R q a j) :
      2 * (((play ask t).run ⟨a,q.length⟩).cost lt) + 6*j ≤
        15*(B+E.length) + 24 := by
    induction t generalizing q a j with
    | ret z =>
      have endBound := budget r E f H nd R size B count a j v.run
      rw [play]
      change 2*0+6*j ≤ _
      omega
    | ask x d k ih =>
      obtain ⟨val,cost⟩ := valid_response nd size answers node v
      have next := publish_valid nd size v node path
      have tail := ih (bit R x d) _ _ _ (node.extend _) (by
        rw [path,actual,List.append_assoc]; rfl) next
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at tail
      rw [cost_play,val]
      simp only
      omega
  exact aux _ [] _ 0 (.here _) rfl start

end LinearMatroid.Runnable.ClientIndex
