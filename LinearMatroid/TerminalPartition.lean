import LinearMatroid.PlayValue

namespace LinearMatroid.Runnable.TerminalPartition
open ClientIndex ClientGeometry
variable {W : Words} {H d : Nat} {f : Forced} {α : Type}

def Same (W : Words) (d : Nat) (L : List Nat) :=
  ∀ x ∈ L, ∀ y ∈ L, (W x).take d = (W y).take d

def Partition (P : List Nat → List Nat → Prop) (L : List Nat) (out : Endpoints) :=
  (out.map Prod.snd).flatten.Perm L ∧ ∀ t ∈ out, P t.1 t.2

def Good (W : Words) (H : Nat) := Partition (fun _ L =>
  L.length ≤ H ∨ ∀ x ∈ L, ∀ y ∈ L, W x = W y)

variable {P : List Nat → List Nat → Prop}
variable {L K : List Nat} {a b : Endpoints}

theorem Partition.append (ha : Partition P L a) (hb : Partition P K b) :
    Partition P (L ++ K) (a ++ b) :=
  ⟨by rw [List.map_append,List.flatten_append]; exact ha.1.append hb.1,
    List.forall_mem_append.mpr ⟨ha.2,hb.2⟩⟩

theorem Partition.perm (ha : Partition P L a) (p : L.Perm K) : Partition P K a :=
  ⟨ha.1.trans p,ha.2⟩

theorem empty : Partition P [] [] := ⟨.refl _, by simp⟩

abbrev Follow (W : Words) (t : Prog α) (Q : α → Prop) :=
  Runs W (fun _ _ => True) t Q

theorem weaken {t : Prog α} {P Q : α → Prop} (h : Follow W t P)
    (imp : ∀ z, P z → Q z) : Follow W t Q := by
  induction t with
  | ret z => exact imp z h
  | ask x d k ih =>
    unfold Follow at h
    rw [Runs] at h
    exact And.intro trivial (ih _ h.2)

theorem groups {body : List Nat → Endpoints → Prog (ForInStep Endpoints)}
    (gs : List (List Nat)) (ha : Partition P L a)
    (part : ∀ g ∈ gs, ∀ u o, Partition P u o → Follow W (body g o)
      (fun z => ∃ out, z = .yield out ∧ Partition P (u ++ g) out)) :
    Follow W (forIn gs a body) (Partition P (L ++ gs.flatten)) := by
  induction gs generalizing L a with
  | nil =>
    rw [List.forIn_nil]
    apply pureRun
    simpa using ha
  | cons g gs ih =>
    rw [List.forIn_cons]
    apply ClientGeometry.seq (part g (by simp) L a ha)
    rintro _ ⟨o,rfl,good⟩
    rw [List.flatten_cons,← List.append_assoc]
    exact ih good (fun l hl => part l (by simp [hl]))

private theorem child (len : ∀ z, (W z).length = H) (lt : d < H) (same : Same W d L)
    (v : Bool) : Same W (d+1) (L.filter fun x => (W x).getD d false == v) := by
  intro x hx y hy
  obtain ⟨mx,bx⟩ := List.mem_filter.mp hx
  obtain ⟨my,by'⟩ := List.mem_filter.mp hy
  have h (z) : d < (W z).length := by rw [len]; exact lt
  rw [List.take_succ_eq_append_getElem (h x), List.take_succ_eq_append_getElem (h y),
    same x mx y my]
  simp only [beq_iff_eq,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (h _),
    Option.getD_some] at bx by'
  rw [bx,by']

theorem partition_client {I : List Nat → List Nat → Prop} (r : List Nat → Nat) (compat : Compatible f H W)
    (component : ∀ C L, I C L → ∀ g ∈ components r C L, I C g)
    (descend : ∀ C g d, I C g → d < H → Same W d g →
      I C (sides W d g).1 ∧ I ((sides W d g).1 ++ C) (sides W d g).2)
    (finishAt : ∀ C g d, I C g → Same W d g → H ≤ d ∨ g.length ≤ H → P C g)
    (fuel : Nat) (C L : List Nat) (depth : d + fuel = H+1) (same : Same W d L)
    (start : I C L) :
    Follow W (clientM r H (treeAsk f) fuel C L d) (Partition P L) := by
  induction fuel generalizing C L d with
  | zero =>
    rw [clientM]
    apply pureRun
    refine ⟨by simp, ?_⟩
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact finishAt _ _ _ start same (.inl (by omega))
  | succ fuel ih =>
    rw [clientM]
    apply ClientGeometry.seq (Q := Partition P ([] ++ (components r C L).flatten))
    case next =>
      intro z hz
      apply pureRun
      exact hz.perm (ComponentFold.components_perm r C L)
    apply groups _ empty
    intro g hg u o ho
    have sub : g ⊆ L := fun _ mem => (ComponentFold.components_perm r C L).subset
      (List.mem_flatten.mpr ⟨g,hg,mem⟩)
    have sg : Same W d g := fun x hx y hy => same x (sub hx) y (sub hy)
    dsimp only
    split
    next stop =>
      apply pureRun
      refine ⟨_,rfl,ho.append ⟨by simp, ?_⟩⟩
      intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact finishAt _ _ _ (component C L start g hg) sg (by simp at stop; change H ≤ d ∨ g.length ≤ H; omega)
    next stop =>
      simp at stop
      have lt : d < H := by omega
      apply ClientGeometry.seq (partitionRun (A := fun _ _ => True) compat lt g ([],[]) (by simp))
      rintro _ rfl
      simp only [List.nil_append]
      let z := (sides W d g).1
      let p := (sides W d g).2
      have perm : (z ++ p).Perm g := by
        simpa [z,p,sides] using List.filter_append_perm (fun x => !(W x).getD d false) g
      obtain ⟨pl,ph⟩ := descend C g d (component C L start g hg) lt sg
      have left := ih C z (d := d+1) (by omega) (by simpa [z,sides] using child compat.1 lt sg false) pl
      have right := ih (z ++ C) p (d := d+1) (by omega)
        (by simpa [p,sides] using child compat.1 lt sg true) ph
      have finish (o' : Endpoints) (h : Partition P (u ++ z) o') :
          Follow W (if (!p.isEmpty) = true then do
              let res ← clientM r H (treeAsk f) fuel (z ++ C) p (d+1)
              pure (ForInStep.yield (o' ++ res)) else pure (ForInStep.yield o'))
            (fun v => ∃ out, v = .yield out ∧ Partition P (u ++ g) out) := by
        have pr : ((u ++ z) ++ p).Perm (u ++ g) := by
          rw [List.append_assoc]; exact perm.append_left _
        split
        · apply ClientGeometry.seq right
          intro a ha
          exact pureRun ⟨_,rfl,(h.append ha).perm pr⟩
        next e =>
          have ep : p = [] := by simpa using e
          rw [ep,List.append_nil] at pr
          exact pureRun ⟨_,rfl,h.perm pr⟩
      split
      · apply ClientGeometry.seq left
        exact fun _ h => finish _ (ho.append h)
      next e =>
        have ez : z = [] := by simpa [z] using e
        exact finish o (by simpa [ez] using ho)

theorem client (r : List Nat → Nat) (compat : Compatible f H W)
    (fuel : Nat) (C L : List Nat) (depth : d + fuel = H+1) (same : Same W d L) :
    Follow W (clientM r H (treeAsk f) fuel C L d) (Good W H L) := by
  apply partition_client (I := fun _ _ => True) r compat (by simp) (by simp) _ fuel C L depth same trivial
  intro _ g i _ sg stop
  rcases stop with last | small
  · right
    intro x hx y hy
    simpa only [List.take_of_length_le (show (W x).length ≤ i by rw [compat.1]; omega),
      List.take_of_length_le (show (W y).length ≤ i by rw [compat.1]; omega)] using sg x hx y hy
  exact .inl small

def terminals (r : List Nat → Nat) (E anchors : List Nat) (lt : Nat → Nat → Bool) :=
  let h := heightOf anchors.length
  let forced := forcedWords anchors h
  (((play (simAsk (candidates r E forced h) anchors h forced) (tree r E forced h)).run
    ⟨initial E forced,0⟩).val lt).1

/-- The terminal lists returned by the actual comparison program
partition E. Any large terminal lies in a single anchor bucket. -/
theorem terminal_spec (r : List Nat → Nat) (E anchors : List Nat) (nd : E.Nodup)
    (w : Nat → Nat) (lt : Nat → Nat → Bool)
    (ord : ∀ x y, lt x y = decide (w x < w y))
    (sorted : anchors.Pairwise (fun a b => w a < w b)) :
    Good (rankWords w anchors (heightOf anchors.length)) (heightOf anchors.length) E
      (terminals r E anchors lt) := by
  let h := heightOf anchors.length
  have weak : anchors.Pairwise (fun a b => w a ≤ w b) :=
    sorted.imp (fun a => Nat.le_of_lt a)
  have ans := split_answers anchors lt (anchorRank w anchors)
    (atLeast_val w lt ord anchors weak) h (rankWords w anchors h)
    (fun _ => rfl) (anchorRank_lt w anchors) r E (forcedWords anchors h) nd
  exact play_value nd (fun _ _ => wordBits_length _ _) ans
    (client r (forced_compatible w anchors h sorted) (h+1) [] E (d := 0) (by omega)
      (by simp [Same]))

end LinearMatroid.Runnable.TerminalPartition
