import LinearMatroid.ComponentWins
import LinearMatroid.ChildWins
import LinearMatroid.ScanResult
import LinearMatroid.SplitExpectation

namespace LinearMatroid.Runnable
open ClientIndex TerminalPartition
variable {r : List Nat → Nat} {w : Nat → Nat} {lt : Nat → Nat → Bool}
  {E anchors : List Nat}

def Faithful (r : List Nat → Nat) (w : Nat → Nat) (E C L : List Nat) :=
  L.Nodup ∧ ∀ x ∈ L, Wins r w C L x ↔ Wins r w [] E x

theorem faithful_terminals (law : Lawful r) (nd : E.Nodup)
    (ord : ∀ x y, lt x y = decide (w x < w y))
    (sorted : anchors.Pairwise (fun a b => w a < w b)) :
    Partition (Faithful r w E) E (terminals r E anchors lt) := by
  let h := heightOf anchors.length
  have weak : anchors.Pairwise (fun a b => w a ≤ w b) :=
    sorted.imp (fun a => Nat.le_of_lt a)
  have ans := split_answers anchors lt (anchorRank w anchors)
    (atLeast_val w lt ord anchors weak) h (rankWords w anchors h)
    (fun _ => rfl) (anchorRank_lt w anchors) r E (forcedWords anchors h) nd
  apply play_value nd (fun _ _ => wordBits_length _ _) ans (A := fun _ _ => True)
  refine partition_client (I := Faithful r w E) r (forced_compatible w anchors h sorted)
    ?_ ?_ (fun _ _ _ good _ _ => good) (h+1) [] E (d := 0) (by omega)
    (by simp [Same]) ⟨nd,fun _ _ => Iff.rfl⟩
  · intro C L good g hg
    obtain ⟨sub,ng,_⟩ := ExchangeCuts.componentMinor law good.1
      (ExchangeCuts.greedyBasis law C L) hg
    exact ⟨ng,fun x hx => (ExchangeCuts.component_wins law w good.1 hg hx).trans
      (good.2 x (sub hx))⟩
  · intro C g d good small same
    obtain ⟨l,u⟩ := child_wins law w anchors (C := C) small same
    constructor
    · exact ⟨List.Pairwise.filter _ good.1,fun x hx =>
        (l x hx).trans (good.2 x (List.mem_filter.mp hx).1)⟩
    exact ⟨List.Pairwise.filter _ good.1,fun x hx =>
      (u x hx).trans (good.2 x (List.mem_filter.mp hx).1)⟩

theorem finish_all (law : Lawful r) (ord : ∀ x y, lt x y = decide (w x < w y))
    (inj : ∀ a b, w a = w b → a = b) (L : Endpoints)
    (good : ∀ t ∈ L, Faithful r w E t.1 t.2) (a : List Nat) (x : Nat) :
    x ∈ (forIn L a (finishOne r)).val lt ↔
      x ∈ a ∨ (x ∈ (L.map Prod.snd).flatten ∧ Wins r w [] E x) := by
  induction L generalizing a with
  | nil => rw [List.forIn_nil,val_pure]; simp
  | cons t L ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp good
    obtain ⟨b,eq,mem⟩ := finish_value law ord inj t head.1 a
    rw [List.forIn_cons,val_bind,eq]
    change x ∈ (forIn L b (finishOne r)).val lt ↔ _
    rw [ih tail,mem,List.map_cons,List.flatten_cons,List.mem_append]
    by_cases h : x ∈ t.2
    · rw [head.2 x h]; grind
    simp [h]

/-- Direct correctness of the comparison-bounded program, for every
duplicate-free sample. No certificate check or fallback is used. -/
theorem splitProg_correct (law : Lawful r) (ord : ∀ x y, lt x y = decide (w x < w y))
    (inj : ∀ a b, w a = w b → a = b) (nd : E.Nodup) {s : List Nat} (ns : s.Nodup) (x : Nat) :
    (splitProg r E s).val lt x = true ↔ x ∈ E ∧ Wins r w [] E x := by
  let a := (sortM s.length s).val lt
  have partition := faithful_terminals law nd ord (sorted_sample ord inj ns).2
  unfold splitProg
  rw [val_bind]
  dsimp only
  rw [val_bind,val_bind,val_pure]
  change ((forIn (terminals r E a lt) [] (finishOne r)).val lt).contains x = true ↔ _
  rw [List.contains_iff_mem,finish_all law ord inj _ partition.2, partition.1.mem_iff]
  simp

end LinearMatroid.Runnable

namespace LinearMatroid.Runnable

/-- Follow one branch per comparison and collect the cost in that
same traversal. -/
def Prog.counted {α : Type} (lt : Nat → Nat → Bool) : Prog α → α × Nat
  | .ret a => (a,0)
  | .ask x y k =>
    let result := (k (lt x y)).counted lt
    (result.1,result.2+1)

theorem Prog.counted_spec {α : Type} (lt : Nat → Nat → Bool) (p : Prog α) :
    p.counted lt = (p.val lt,p.cost lt) := by
  induction p with
  | ret => rfl
  | ask x y k ih => simp [counted,ih,val,cost,Nat.add_comm]

def splitDirect (r : List Nat → Nat) (lt : Nat → Nat → Bool) (E sample : List Nat) :
    List Nat × Nat :=
  let result := (splitProg r E sample).counted lt
  (E.filter result.1,result.2)

theorem splitDirect_spec {r : List Nat → Nat} {w : Nat → Nat} {lt : Nat → Nat → Bool}
    {E : List Nat} (law : Lawful r) (ord : ∀ x y, lt x y = decide (w x < w y))
    (inj : ∀ a b, w a = w b → a = b) (nd : E.Nodup) :
    (∀ s : List Nat, s.Nodup → ∀ x, x ∈ (splitDirect r lt E s).1 ↔ x ∈ E ∧ Wins r w [] E x) ∧
    SampleMass.mass (skipCount E.length) (fun s => (splitDirect r lt E s).2) E ≤
      (skipCount E.length+1)^E.length * ((108 + 16*sampleDepth E.length)*E.length + 12) := by
  constructor
  · intro s ns x
    simp only [splitDirect,Prog.counted_spec,List.mem_filter,splitProg_correct law ord inj nd ns]
    simp
  · simp only [splitDirect,Prog.counted_spec]
    exact split_expected law ord inj nd

end LinearMatroid.Runnable
