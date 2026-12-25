import LinearMatroid.TraceWords
import LinearMatroid.Discount

namespace LinearMatroid.Runnable
variable {α : Type}

def Script.bits (t : Script) (x : Nat) :=
  (t.filter (fun q => q.1.1 == x)).map Prod.snd

theorem Script.word (t : Script) (u x : Nat) :
    (t.candidate u).word x = t.bits x := by
  simp [candidate, Cand.word, TraceWords.fold_word, bits]

theorem Script.append (a b : Script) (x : Nat) :
    Script.bits (a ++ b) x = a.bits x ++ b.bits x := by
  simp [bits]

/-- The client has exposed a public path and reached a subtree. -/
inductive AtNode : Prog α → Script → Prog α → Prop
  | here (t) : AtNode t [] t
  | down {k : Bool → Prog α} {t path} (x d : Nat) (b : Bool)
      (tail : AtNode (k b) path t) :
      AtNode (.ask x d k) (((x,d),b) :: path) t

theorem mem_ask (k : Bool → Prog α) (x d : Nat) (s : Script) :
    s ∈ scripts (.ask x d k) ↔ ∃ b t, t ∈ scripts (k b) ∧ s = ((x,d),b) :: t := by
  simp only [scripts, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨t,h,rfl⟩|⟨t,h,rfl⟩)
    · exact ⟨false,t,h,rfl⟩
    · exact ⟨true,t,h,rfl⟩
  · rintro ⟨(_|_),t,h,rfl⟩
    · exact .inl ⟨t,h,rfl⟩
    · exact .inr ⟨t,h,rfl⟩

theorem replay_prefix {t u : Prog α} {p s : Script} (node : AtNode t p u)
    (mem : s ∈ scripts t) (agree : p.map Prod.snd <+: s.map Prod.snd) :
    ∃ rest ∈ scripts u, s = p ++ rest := by
  induction node generalizing s with
  | here => exact ⟨s,mem,rfl⟩
  | down x d b _ ih =>
    obtain ⟨c,r,h,rfl⟩ := (mem_ask _ _ _ _).mp mem
    rw [List.map_cons,List.map_cons,List.cons_prefix_cons] at agree
    obtain ⟨rfl,tail⟩ := agree
    obtain ⟨w,hw,rfl⟩ := ih h tail
    exact ⟨w,hw,rfl⟩

/-- Strict continuation for every candidate surviving the public answers. -/
theorem continuation {t : Prog α} {k : Bool → Prog α} {p : Script} {x d unit : Nat}
    (node : AtNode t p (.ask x d k)) (c : Cand)
    (mem : c ∈ (scripts t).map (Script.candidate unit))
    (agree : p.map Prod.snd <+: c.ans) :
    Discount.Strict (p.bits x) (c.word x) := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
  obtain ⟨r,hr,rfl⟩ := replay_prefix node hs agree
  obtain ⟨b,z,_,rfl⟩ := (mem_ask _ _ _ _).mp hr
  rw [Script.word, Script.append]
  refine ⟨List.prefix_append _ _, ?_⟩
  simp [Script.bits]

theorem scripts_nodup (t : Prog α) :
    ((scripts t).map (List.map Prod.snd)).Nodup := by
  induction t with
  | ret => simp [scripts]
  | ask x d k ih =>
    have part (b : Bool) :
        (((scripts (k b)).map (((x,d),b) :: ·)).map (List.map Prod.snd)).Nodup := by
      rw [List.map_map]
      have a := List.pairwise_map.mp (ih b)
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (by intro u v h; simpa using h) a
    rw [scripts, List.map_append, List.nodup_append]
    refine ⟨part false,part true,?_⟩
    simp

def actual (R : Nat → List Bool) : Prog α → Script
  | .ret _ => []
  | .ask x d k =>
    let b := (R x).getD d false
    ((x,d),b) :: actual R (k b)

theorem actual_mem (R : Nat → List Bool) (t : Prog α) : actual R t ∈ scripts t := by
  induction t with
  | ret => simp [scripts, actual]
  | ask x d k ih => exact (mem_ask _ _ _ _).mpr ⟨_,_,ih ((R x).getD d false),rfl⟩

/-- Each request reads the next bit and stays inside the word. -/
def Sequential (t : Prog α) (E : List Nat) (H : Nat) :=
  ∀ p x d k, AtNode t p (.ask x d k) → x ∈ E ∧ d < H ∧ (Script.bits p x).length = d

theorem AtNode.extend {t : Prog α} {k : Bool → Prog α} {p : Script} {x d : Nat}
    (node : AtNode t p (.ask x d k)) (b : Bool) :
    AtNode t (p ++ [((x,d),b)]) (k b) := by
  generalize e : Prog.ask x d k = u at node
  induction node with
  | here => rw [← e]; exact .down x d b (.here _)
  | down i j a _ ih => exact .down i j a (ih e)

theorem true_prefix {t : Prog α} {E : List Nat} {H : Nat}
    (seq : Sequential t E H) (R : Nat → List Bool) (size : ∀ x ∈ E, (R x).length = H)
    (y : Nat) : (actual R t).bits y <+: R y := by
  have aux (u : Prog α) (p : Script) (node : AtNode t p u) (ok : p.bits y <+: R y) :
      Script.bits (p ++ actual R u) y <+: R y := by
    induction u generalizing p with
    | ret => simpa [actual] using ok
    | ask x d k ih =>
      let b := (R x).getD d false
      rw [actual]
      change Script.bits (p ++ ((x,d),b) :: actual R (k b)) y <+: R y
      rw [← List.singleton_append, ← List.append_assoc]
      apply ih b _ (node.extend b)
      rw [Script.append]
      by_cases xy : x = y
      · subst y
        obtain ⟨mem,lt,eq⟩ := seq _ _ _ _ node
        have h : d < (R x).length := by rw [size x mem]; exact lt
        have a := List.prefix_iff_eq_take.mp ok
        rw [eq] at a
        have be : b = (R x)[d] := by simp [b,h]
        rw [a,be]
        have pr := List.take_prefix (d+1) (R x)
        rw [List.take_succ_eq_append_getElem h] at pr
        simpa [Script.bits] using pr
      · simpa [Script.bits,xy] using ok
  simpa using aux t [] (.here _) (by simp [Script.bits])

end LinearMatroid.Runnable
