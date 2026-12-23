import LinearMatroid.TwoLocal
import LinearMatroid.TwoPath

namespace LinearMatroid.Two
open Offline
open TwoEndpoints (Counts)

abbrev SummaryLemma := ∀ (u : Path) (s : Nat) (w : Weight),
    (u.flatMap Prod.fst).Nodup → injective w → ∃ p v, Summarizes u s w p v

inductive Wrap where
  | nil
  | step (u : Wrap) (s : Tree) (k j : Nat)

def labels : Wrap → IDs
  | .nil => []
  | .step u s _ _ => labels u ++ ids s

def feed (f : Test) (x : Counts) : Wrap → Counts
  | .nil => x
  | .step u s k j => act (plus (feed f x u) (eval f s)) 0 0 k j

def detached (f : Test) (r a : IDs) := bags f r [] a

private theorem factor {K : Worlds} {w : Weight} (hw : K w)
    (u : Wrap) (known : Known K (labels u)) :
    ∃ (r a : IDs) (v : Path), (r ++ a ++ v.flatMap Prod.fst).Perm (labels u) ∧
      ∀ z, K z → ∀ t x, feed (cheap z t) x u =
        plus (pathEval (cheap z t) v x) (detached (cheap z t) r a) := by
  induction u with
  | nil => exact ⟨[],[],[],.refl _,by intros; simp [feed,plus,pathEval,detached,bags]⟩
  | step u s k j ih =>
    obtain ⟨r,a,v,p,e⟩ := ih (known.sub (fun _ h => List.mem_append_left _ h))
    obtain ⟨d,l,b,q,g⟩ := materialize (s:=s) hw (known.sub (fun _ h => List.mem_append_right _ h))
    refine ⟨r++d,a++b,v++[(l,k,j)],?_,fun z hz t x => ?_⟩
    · apply List.Perm.trans _ (p.append q)
      rw [List.perm_iff_count]
      intro i
      simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.count_append,List.count_nil]
      omega
    · rw [feed,e z hz,g z hz]
      simp only [plus,act,pathEval,List.foldl_append,List.foldl_cons,List.foldl_nil,detached,
        bags,List.countP_append,List.countP_nil,List.length_nil,Counts.mk.injEq]
      omega

private def isolate (r a : IDs) : Tree :=
  .join (.batch .nil r r.length 0) (.batch .nil a 0 a.length)

private theorem isolated (r a : IDs) (f : Test) :
    eval f (isolate r a) = detached f r a := by
  have h := List.countP_le_length (l:=r) (p:=f)
  simp [isolate,eval,plus,act,detached,bags,Nat.min_eq_right h,Nat.sub_eq_zero_of_le h]

private theorem put {K : Worlds} {w : Weight} (hw : K w) (u : Path)
    (known : Known K (u.flatMap Prod.fst)) (s : Tree) (ss : Sorted K s) :
    ∃ b, Sorted K b ∧ cost b = cost s + u.length ∧
      (ids b).Perm (ids s ++ u.flatMap Prod.fst) ∧
      ∀ f, eval f b = pathEval f u (eval f s) := by
  induction u generalizing s with
  | nil => exact ⟨s,ss,rfl,by simp,fun _ => rfl⟩
  | cons x u ih =>
    rcases x with ⟨xs,k,j⟩
    rw [List.flatMap_cons] at known
    obtain ⟨ys,p,g⟩ := arrange (xs:=xs) hw (known.sub (fun _ h => List.mem_append_left _ h))
    obtain ⟨b,sb,c,q,e⟩ := ih (known.sub (fun _ h => List.mem_append_right _ h))
      (.batch s ys k j) ⟨ss,g⟩
    refine ⟨b,sb,?_,?_,fun f => ?_⟩
    · rw [c,cost,List.length_cons]; omega
    · rw [List.flatMap_cons,←List.append_assoc]
      exact q.trans ((p.append_left _).append_right _)
    · rw [e,eval,p.length_eq,p.countP_eq]; rfl

/-- Summary including all internal side decisions. -/
private def WrapSummary (n : Nat) (v : Path) (s : Nat) (w : Weight) (r a : IDs) :=
  ∃ (d : Tree) (y : Path), cost d + List.length y ≤ n ∧
    (ids d ++ y.flatMap Prod.fst).Perm (r ++ a ++ v.flatMap Prod.fst) ∧
    ∀ z, agrees w z (v.flatMap Prod.fst) → ∀ i (x : Counts), x.size = s → x.live ≤ s →
      pathEval (cheap z i) y (plus x (eval (cheap z i) d)) =
        plus (pathEval (cheap z i) v x) (detached (cheap z i) r a)

private theorem path_shift (l : Path) (x : Counts) (f : Test) (r a : IDs) :
    pathEval f l (plus x (detached f r a)) = plus (pathEval f l x) (detached f r a) := by
  induction l generalizing x with
  | nil => rfl
  | cons o l ih =>
    unfold pathEval at *
    rw [List.foldl_cons,List.foldl_cons]
    rw [← ih]
    congr 1
    simp only [plus,act,detached,bags,List.countP_nil,List.length_nil,Counts.mk.injEq]
    omega

private theorem compressUsing {n : Nat}
    (summ : ∀ (v : Path) (s : Nat) (w : Weight),
      (v.flatMap Prod.fst).Nodup → injective w → ∀ r a, WrapSummary n v s w r a)
    {K : Worlds} {w : Weight} (hw : K w)
    (safe : injective w) (s : Tree) (ss : Sorted K s)
    (u : Wrap) (nd : (labels u).Nodup) (known : Known K (labels u)) :
    ∃ t, Sorted K t ∧ (ids t).Perm (ids s ++ labels u) ∧ cost t ≤ cost s + n ∧
    ∀ z, K z → ∀ i, eval (cheap z i) t = feed (cheap z i) (eval (cheap z i) s) u := by
  obtain ⟨r,a,v,p,e⟩ := factor hw u known
  have kv : Known K (v.flatMap Prod.fst) := known.sub (fun _ h => p.subset (List.mem_append_right _ h))
  obtain ⟨d,y,c,q,g⟩ := summ v (size s) w (List.nodup_append.mp (p.nodup_iff.mpr nd)).2.1 safe r a
  have pr := q.trans p
  have z := known.sub pr.subset
  obtain ⟨d',sd,pd,cd,ed⟩ := arrangeTree (s:=d) hw (z.sub (fun _ h => List.mem_append_left _ h))
  obtain ⟨t,st,ct,pt,et⟩ := put hw y (z.sub (fun _ h => List.mem_append_right _ h))
    (.join s d') ⟨ss,sd⟩
  refine ⟨t,st,?_,?_,fun z hz i => ?_⟩
  · apply pt.trans
    rw [ids,List.append_assoc]
    exact ((pd.append_right _).trans pr).append_left _
  · rw [ct,cost,cd]; omega
  · rw [et,e z hz,eval,ed]
    exact g z (kv w z hw hz) i _ (size_eq ..) (live_le ..)

theorem compress (summ : SummaryLemma) {K : Worlds} {w : Weight} (hw : K w)
    (safe : injective w) (s : Tree) (ss : Sorted K s)
    (u : Wrap) (nd : (labels u).Nodup) (known : Known K (labels u)) :
    ∃ t, Sorted K t ∧ (ids t).Perm (ids s ++ labels u) ∧ cost t ≤ cost s + 8 ∧
    ∀ z, K z → ∀ i, eval (cheap z i) t = feed (cheap z i) (eval (cheap z i) s) u := by
  refine compressUsing ?_ hw safe s ss u nd known
  intro v m w du inj r a
  obtain ⟨b,y,_,c,q,g⟩ := summ v m w du inj
  refine ⟨.join (isolate r a) b,y,?_,?_,?_⟩
  · simp only [cost,isolate]; omega
  · simp only [isolate,ids,List.nil_append,List.append_assoc]
    exact (q.append_left a).append_left r
  intro z hz i x size le
  rw [g z hz i _ size le,←path_shift]
  congr 1
  simp only [eval,isolated,plus,Counts.mk.injEq]
  omega

/-- The concrete path always reserves one detached rejection batch and one
detached acceptance batch. Pool each with the matching side decisions,
so closing even a path with arbitrary side trees costs at most six batches. -/
theorem compressSix {K : Worlds} {w : Weight} (hw : K w)
    (safe : injective w) (s : Tree) (ss : Sorted K s)
    (u : Wrap) (nd : (labels u).Nodup) (known : Known K (labels u)) :
    ∃ t, Sorted K t ∧ (ids t).Perm (ids s ++ labels u) ∧ cost t ≤ cost s + 6 ∧
    ∀ z, K z → ∀ i, eval (cheap z i) t = feed (cheap z i) (eval (cheap z i) s) u := by
  refine compressUsing ?_ hw safe s ss u nd known
  intro v m w du inj r a
  have ex : ∀ x, ∃ b, PathProof.classes v m w x b := fun x => PathProof.classify v m w x inj du
  let p : PathProof.Paint := fun x => Classical.choose (ex x)
  have ok : PathProof.Painted v m w p := fun x => Classical.choose_spec (ex x)
  obtain ⟨f,g,ends⟩ := PathProof.rooms v m w inj du p ok
  let b := PathProof.bucket (PathProof.labels v) p
  obtain ⟨_,c,q,h⟩ := PathProof.summary v m w inj du p ok f g ends
  refine ⟨isolate (r ++ b .rr) (a ++ b .aa),PathProof.short b f g,?_,?_,?_⟩
  · simp [cost,isolate,PathProof.short]
  · apply List.Perm.trans _ (q.append_left (r ++ a))
    rw [List.perm_iff_count]
    intro i
    simp only [isolate,ids,PathProof.detach,List.nil_append,List.count_append,b]
    omega
  intro z hz i x size le
  rw [h z hz i _ size le,←path_shift]
  congr 1
  simp only [isolated,PathProof.detached,plus,Counts.mk.injEq,b,detached,bags,
    List.countP_append,List.countP_nil,List.length_nil]
  simp only [true_and]
  omega

end LinearMatroid.Two
