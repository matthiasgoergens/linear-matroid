import LinearMatroid.TwoBuffer
import LinearMatroid.TwoInvariant

/-! Executable path packing. We first evaluate the small side trees,
then classify their live labels by the two extreme incoming orders.
The numeric keys used by this module can be ranks from a local cache.
The uninspected base tree contributes only its live size. -/
namespace LinearMatroid.Two
open Offline
open TwoEndpoints (Counts)
open TwoHeap (reference sorted)

namespace Packing

/-- Detach decisions already made in the side trees. -/
def sides (w : Weight) : Wrap → IDs × IDs × Path
  | .nil => ([],[],[])
  | .step u t k j =>
    let (r,a,v) := sides w u
    let b := reference w t
    (r ++ b.rejected, a ++ b.accepted, v ++ [(b.live,k,j)])

theorem sides_spec (w z : Weight) (inj : injective w) (u : Wrap)
    (agr : agrees w z (labels u)) :
    let (r,a,v) := sides w u
    (r ++ a ++ v.flatMap Prod.fst).Perm (labels u) ∧
    ∀ i x, feed (cheap z i) x u =
      plus (pathEval (cheap z i) v x) (detached (cheap z i) r a) := by
  induction u with
  | nil => exact ⟨.refl _,by intros; simp [feed,plus,pathEval,detached,bags]⟩
  | step u t k j ih =>
    specialize ih (fun x hx y hy => agr x (List.mem_append_left _ hx) y (List.mem_append_left _ hy))
    have order := TwoHeap.ordered_reference t w z inj
      (fun x hx y hy => agr x (List.mem_append_right _ hx) y (List.mem_append_right _ hy))
    rw [sides,order]
    cases h : sides w u with
    | mk r av =>
      cases av with
      | mk a v =>
        rw [h] at ih
        obtain ⟨p,e⟩ := ih
        refine ⟨?_,fun i x => ?_⟩
        · apply List.Perm.trans _ (p.append (TwoHeap.partition z t))
          rw [List.perm_iff_count]
          intro l
          simp only [TwoHeap.BagIds,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
            List.count_append,List.count_nil]
          omega
        · rw [feed,e i,TwoHeap.evaluation]
          simp only [TwoHeap.counts,← TwoHeap.cheap_cnt,plus,act,pathEval,List.foldl_append,
            List.foldl_cons,List.foldl_nil,detached,bags,List.countP_append,List.countP_nil,
            List.length_nil,Counts.mk.injEq]
          omega

open PathProof (Paint Shade R A c bucket)

private instance (v : Path) (s q : Nat) (w : Weight) (x : Nat) : Decidable (R v s q w x) := by
  unfold R
  infer_instance

private instance (v : Path) (s q : Nat) (w : Weight) (x : Nat) : Decidable (A v s q w x) := by
  unfold A
  infer_instance

/-- Each label is rejected, live, or accepted in each of two runs.
Monotonicity rules out three of the nine pairs. -/
def paint (v : Path) (m : Nat) (w : Weight) : Paint := fun x =>
  if A v m 0 w x then .aa
  else if R v m m w x then .rr
  else if R v m 0 w x then
    if A v m m w x then .ra else .rl
  else if A v m m w x then .la else .ll

theorem painted (v : Path) (m : Nat) (w : Weight)
    (inj : injective w) (nd : (PathProof.labels v).Nodup) :
    PathProof.Painted v m w (paint v m w) := by
  intro x
  obtain ⟨lo,hi⟩ := PathProof.monotone v m w x inj nd
  unfold paint
  split
  · exact ⟨by assumption,hi (by assumption)⟩
  split
  · exact ⟨lo (by assumption),by assumption⟩
  split <;> split <;> simp only [PathProof.classes,PathProof.L] <;> exact by
    repeat' first | assumption | constructor

def byShade (data : List (Nat × Shade)) (a : Shade) : IDs :=
  (data.filter (fun e => decide (e.2 = a))).map Prod.fst

theorem buckets_eq (xs : IDs) (p : Paint) :
    byShade (xs.map (fun x => (x,p x))) = bucket xs p := by
  funext a
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : p x = a <;> simp [byShade,bucket,h] at ih ⊢ <;> exact ih

/-- Six batches, with the two terminal decision bags pooled with
the like decisions of the side trees. -/
def compact (w : Weight) (m : Nat) (r a : IDs) (v : Path) : Tree × Path :=
  -- Bind the list here so the compiler cannot eta-expand a function
  -- returning buckets and recalculate every colour on each lookup.
  let data := (PathProof.labels v).map (fun x => (x,paint v m w x))
  let b := byShade data
  let ends := c v m m (cheap w 0)
  let f := ends.rejected - ((b .rl).length + (b .ra).length)
  (isolate (r ++ b .rr) (a ++ b .aa), PathProof.short b f ends.accepted)

theorem compact_spec (w : Weight) (m : Nat) (r a : IDs) (v : Path)
    (nd : (v.flatMap Prod.fst).Nodup) (inj : injective w) :
    let (d,y) := compact w m r a v
    cost d + y.length ≤ 6 ∧
    (ids d ++ y.flatMap Prod.fst).Perm (r ++ a ++ v.flatMap Prod.fst) ∧
    ∀ z, agrees w z (v.flatMap Prod.fst) → ∀ i (x : Counts), x.size = m → x.live ≤ m →
      pathEval (cheap z i) y (plus x (eval (cheap z i) d)) =
        plus (pathEval (cheap z i) v x) (detached (cheap z i) r a) := by
  let p := paint v m w
  have ok : PathProof.Painted v m w p := painted v m w inj nd
  obtain ⟨f,g,ends⟩ := PathProof.rooms v m w inj nd p ok
  let b := bucket (PathProof.labels v) p
  have fe : (c v m m (cheap w 0)).rejected - ((b .rl).length + (b .ra).length) = f := by
    rw [ends.r]
    unfold b
    omega
  have comp : compact w m r a v =
      (isolate (r ++ b .rr) (a ++ b .aa),PathProof.short b f g) := by
    dsimp only [compact]
    rw [buckets_eq]
    change (_,PathProof.short b _ _) = _
    rw [fe,ends.a]
  rw [comp]
  obtain ⟨_,_,q,h⟩ := PathProof.summary v m w inj nd p ok f g ends
  refine ⟨by simp [cost,isolate,PathProof.short],?_,?_⟩
  · apply List.Perm.trans _ (q.append_left (r ++ a))
    rw [List.perm_iff_count]
    intro i
    simp only [isolate,ids,PathProof.detach,List.nil_append,List.count_append,b]
    omega
  intro z hz i x sz le
  rw [h z hz i _ sz le,←path_shift]
  congr 1
  simp only [isolated,PathProof.detached,plus,Counts.mk.injEq,b,detached,bags,
    List.countP_append,List.countP_nil,List.length_nil]
  simp only [true_and]
  omega

private theorem local_sort {w z : Weight} {xs : IDs} (agr : agrees w z xs) :
    (sorted w xs).Perm xs ∧ ∀ v, v = z → (sorted w xs).Pairwise (fun i j => v i ≤ v j) := by
  have p : (sorted w xs).Perm xs := List.mergeSort_perm _ _
  refine ⟨p,?_⟩
  rintro _ rfl
  exact (TwoHeap.sorted_pairwise w xs).imp_of_mem (fun hx hy =>
    (agr _ (p.subset hx) _ (p.subset hy)).mp)

/-- Sort only the detached summaries, never the unknown base. -/
def arrangeLocal (w : Weight) : Tree → Tree
  | .nil => .nil
  | .join s t => .join (arrangeLocal w s) (arrangeLocal w t)
  | .batch s xs k j => .batch (arrangeLocal w s) (sorted w xs) k j

private theorem arrange_spec {w z : Weight} {s : Tree} (agr : agrees w z (ids s)) :
    Sorted (fun v => v = z) (arrangeLocal w s) ∧ (ids (arrangeLocal w s)).Perm (ids s) ∧
    cost (arrangeLocal w s) = cost s ∧ ∀ f, eval f (arrangeLocal w s) = eval f s := by
  induction s with
  | nil => exact ⟨trivial,.refl _,rfl,fun _ => rfl⟩
  | join a b ia ib =>
    obtain ⟨sx,px,cx,ex⟩ := ia (fun x hx y hy =>
      agr x (List.mem_append_left _ hx) y (List.mem_append_left _ hy))
    obtain ⟨sy,py,cy,ey⟩ := ib (fun x hx y hy =>
      agr x (List.mem_append_right _ hx) y (List.mem_append_right _ hy))
    rw [arrangeLocal]
    exact ⟨⟨sx,sy⟩,px.append py,by simp [cost,cx,cy],fun f => by rw [eval,eval,ex,ey]⟩
  | batch a xs k j ih =>
    obtain ⟨sx,px,cx,ex⟩ := ih (fun x hx y hy =>
      agr x (List.mem_append_left _ hx) y (List.mem_append_left _ hy))
    obtain ⟨p,g⟩ := local_sort (xs:=xs) (w:=w) (z:=z) (fun x hx y hy =>
      agr x (List.mem_append_right _ hx) y (List.mem_append_right _ hy))
    rw [arrangeLocal]
    exact ⟨⟨sx,g⟩,px.append p,by simp [cost,cx],
      fun f => by rw [eval,eval,ex,p.length_eq,p.countP_eq]⟩

def put (w : Weight) (s : Tree) : Path → Tree
  | [] => s
  | (xs,k,j)::u => put w (.batch s (sorted w xs) k j) u

private theorem put_spec {w z : Weight} (u : Path) (agr : agrees w z (u.flatMap Prod.fst))
    (s : Tree) (ss : Sorted (fun v => v = z) s) :
    Sorted (fun v => v = z) (put w s u) ∧ cost (put w s u) = cost s + u.length ∧
    (ids (put w s u)).Perm (ids s ++ u.flatMap Prod.fst) ∧
    ∀ f, eval f (put w s u) = pathEval f u (eval f s) := by
  induction u generalizing s with
  | nil => exact ⟨ss,rfl,by simp [put],fun _ => rfl⟩
  | cons t u ih =>
    rcases t with ⟨xs,k,j⟩
    rw [List.flatMap_cons] at agr
    obtain ⟨p,g⟩ := local_sort (xs:=xs) (w:=w) (z:=z) (fun x hx y hy =>
      agr x (List.mem_append_left _ hx) y (List.mem_append_left _ hy))
    obtain ⟨sb,ct,q,e⟩ := ih (fun x hx y hy =>
      agr x (List.mem_append_right _ hx) y (List.mem_append_right _ hy))
      (.batch s (sorted w xs) k j) ⟨ss,g⟩
    rw [put]
    refine ⟨sb,?_,?_,fun f => ?_⟩
    · rw [ct,cost,List.length_cons]; omega
    · rw [List.flatMap_cons,←List.append_assoc]
      exact q.trans ((p.append_left _).append_right _)
    · rw [e,eval,p.length_eq,p.countP_eq]; rfl

end Packing

open Packing (sides compact put arrangeLocal)

private def packGeneral (w : Weight) (s : Tree) (u : Wrap) : Tree :=
  let (r,a,v) := sides w u
  let (d,y) := compact w (size s) r a v
  put w (.join s (arrangeLocal w d)) y

private theorem general_spec (w : Weight) (safe : injective w) (s : Tree) (u : Wrap)
    (nd : (labels u).Nodup) (z : Weight) (_inj : injective z)
    (ss : Sorted (fun v => v = z) s) (agr : agrees w z (labels u)) :
    let t := packGeneral w s u
    Sorted (fun v => v = z) t ∧ (ids t).Perm (ids s ++ labels u) ∧ cost t ≤ cost s + 6 ∧
    ∀ i, eval (cheap z i) t = feed (cheap z i) (eval (cheap z i) s) u := by
  have side := Packing.sides_spec w z safe u agr
  unfold packGeneral
  obtain ⟨r,a,v,ev⟩ : ∃ r a v, sides w u = (r,a,v) := ⟨_,_,_,rfl⟩
  rw [ev] at side ⊢
  obtain ⟨p,e⟩ := side
  have dv := (List.nodup_append.mp (p.nodup_iff.mpr nd)).2.1
  have small := Packing.compact_spec w (size s) r a v dv safe
  obtain ⟨d,y,dy⟩ : ∃ d y, compact w (size s) r a v = (d,y) := ⟨_,_,rfl⟩
  dsimp only at *
  rw [dy] at small ⊢
  obtain ⟨c,q,g⟩ := small
  have pr := q.trans p
  have kv : agrees w z (v.flatMap Prod.fst) := fun x hx l hl =>
    agr x (p.subset (List.mem_append_right _ hx)) l (p.subset (List.mem_append_right _ hl))
  have known : agrees w z (ids d ++ y.flatMap Prod.fst) :=
    fun x hx l hl => agr x (pr.subset hx) l (pr.subset hl)
  obtain ⟨sd,pd,cd,ed⟩ := Packing.arrange_spec (s:=d) (w:=w) (z:=z) (fun x hx l hl =>
    known x (List.mem_append_left _ hx) l (List.mem_append_left _ hl))
  obtain ⟨st,ct,pt,et⟩ := Packing.put_spec (w:=w) (z:=z) y (fun x hx l hl =>
    known x (List.mem_append_right _ hx) l (List.mem_append_right _ hl))
    (.join s (arrangeLocal w d)) ⟨ss,sd⟩
  refine ⟨st,?_,?_,fun i => ?_⟩
  · apply pt.trans
    rw [ids,List.append_assoc]
    exact ((pd.append_right _).trans pr).append_left _
  · rw [ct,cost,cd]; dsimp only at c; omega
  · rw [et,e i,eval,ed]
    exact g z kv i _ (size_eq ..) (live_le ..)

/-- A terminal has no unknown incoming elements. Evaluate it once and
separate its three bags instead of running the two extreme simulations. -/
def packTerminal (w : Weight) (s : Tree) : Tree :=
  let b := reference w s
  arrangeLocal w (.batch (isolate b.rejected b.accepted) b.live 0 0)

theorem packTerminal_spec (w : Weight) (safe : injective w) (s : Tree)
    (z : Weight) (agr : agrees w z (ids s)) :
    Sorted (fun v => v = z) (packTerminal w s) ∧ (ids (packTerminal w s)).Perm (ids s) ∧
    cost (packTerminal w s) ≤ 3 ∧ ∀ i, eval (cheap z i) (packTerminal w s) = eval (cheap z i) s := by
  unfold packTerminal
  rw [TwoHeap.ordered_reference s w z safe agr]
  let b := reference z s
  let t := Tree.batch (isolate b.rejected b.accepted) b.live 0 0
  have p : (ids t).Perm (ids s) := by
    apply List.Perm.trans _ (TwoHeap.partition z s)
    rw [List.perm_iff_count]
    intro i
    simp only [t,b,TwoHeap.BagIds,ids,isolate,List.nil_append,List.count_append]
    omega
  obtain ⟨st,pt,ct,et⟩ := Packing.arrange_spec (s:=t) (w:=w) (z:=z)
    (fun x hx y hy => agr x (p.subset hx) y (p.subset hy))
  refine ⟨st,pt.trans p,Nat.le_trans (Nat.le_of_eq ct) (by simp [cost,t,isolate]),fun i => ?_⟩
  change eval _ (arrangeLocal w t) = _
  rw [et,TwoHeap.evaluation z i s]
  have le := List.countP_le_length (l:=b.live) (p:=cheap z i)
  simp only [t,eval,isolated,detached,bags,act,TwoHeap.counts,← TwoHeap.cheap_cnt,
    List.countP_nil,List.length_nil,Counts.mk.injEq]
  unfold b at *
  omega

/-- Executable six-batch summary of a path of side trees. -/
def packPath (w : Weight) (s : Tree) (u : Wrap) : Tree :=
  match s, u with
  | _, .nil => s
  | .nil, .step .nil t 0 0 => packTerminal w t
  | _, _ => packGeneral w s u

theorem packPath_spec (w : Weight) (safe : injective w) (s : Tree) (u : Wrap)
    (nd : (labels u).Nodup) (z : Weight) (inj : injective z)
    (ss : Sorted (fun v => v = z) s) (agr : agrees w z (labels u)) :
    let t := packPath w s u
    Sorted (fun v => v = z) t ∧ (ids t).Perm (ids s ++ labels u) ∧ cost t ≤ cost s + 6 ∧
    ∀ i, eval (cheap z i) t = feed (cheap z i) (eval (cheap z i) s) u := by
  unfold packPath
  split
  · exact ⟨ss,by simp [labels],by omega,fun _ => rfl⟩
  · rename_i t
    have a : agrees w z (ids t) := by simpa [labels] using agr
    obtain ⟨st,pt,ct,et⟩ := packTerminal_spec w safe t z a
    refine ⟨st,by simpa [ids,labels] using pt,Nat.le_trans ct (by decide),fun i => ?_⟩
    have h := live_le (cheap z i) t
    rw [← size_eq (cheap z i)] at h
    simp only [et,feed,eval,plus,act]
    generalize eval (cheap z i) t = x at *
    cases x
    simp at *
    omega
  · exact general_spec w safe _ _ nd z inj ss agr

end LinearMatroid.Two
