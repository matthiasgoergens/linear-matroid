import LinearMatroid.TwoSampleLift

/-! Joint construction and accounting of the two-ended sampled tree.
g counts fresh arrival lists and p counts rounded pop phases. -/
namespace LinearMatroid.Two.Sample
open Offline

structure Plan (K : Worlds) (s t : Tree) (pick : Test → IDs) (g p : Nat) : Prop where
  sub : (ids t).Sublist (ids s)
  high : 4*(ids t).length ≤ (ids s).length + 3*g
  covers : size s ≤ 4*size t
  upper : size t ≤ size s
  pops : rank s ≤ 4*rank t + 3*p
  part : ∀ a, (pick a).Sublist (ids s)
  count : ∀ a, 4*(ids t).countP a ≤ (pick a).length + 3*g
  scale : ∀ w, K w → span s t w
  link : ∀ w, K w → injective w → ∀ a x, x ∈ pick a →
    ∃ y ∈ ids t, a y = true ∧ w x ≤ w y ∧ Protect (view s w x) (view t w y)

variable {K : Worlds} {s t u v : Tree} {pick q : Test → IDs} {g p h i : Nat}

theorem Plan.cast {s' : Tree} (P : Plan K s t pick g p)
    (e : ids s = ids s') (ev : ∀ f, eval f s = eval f s') : Plan K s' t pick g p where
  sub := e ▸ P.sub
  high := e ▸ P.high
  covers := by simpa only [size,ev] using P.covers
  upper := by simpa only [size,ev] using P.upper
  pops := by simpa only [rank,ev] using P.pops
  part := fun a => e ▸ P.part a
  count := P.count
  scale := by simpa only [span,ev] using P.scale
  link := by simpa only [view,ev] using P.link

theorem Plan.join (P : Plan K s t pick g p) (Q : Plan K u v q h i)
    (nd : (ids s ++ ids u).Nodup) :
    Plan K (.join s u) (.join t v) (fun a => pick a ++ q a) (g+h) (p+i) := by
  constructor
  · exact P.sub.append Q.sub
  · have := P.high
    have := Q.high
    simp only [ids,List.length_append]; omega
  · have a := P.covers
    have b := Q.covers
    simp only [size,eval,plus] at a b ⊢; omega
  · have a := P.upper
    have b := Q.upper
    simp only [size,eval,plus] at a b ⊢; omega
  · have a := P.pops
    have b := Q.pops
    simp only [rank,eval,plus] at a b ⊢; omega
  · exact fun a => (P.part a).append (Q.part a)
  · intro a
    have := P.count a
    have := Q.count a
    simp only [ids,List.length_append,List.countP_append]; omega
  · intro w hw j
    have := P.scale w hw j
    have := Q.scale w hw j
    simp only [eval,plus]; omega
  · intro w hw inj a x hx
    have dis : ∀ x ∈ ids s, x ∉ ids u := fun x a b => (List.nodup_append.mp nd).2.2 x a x b rfl
    rcases List.mem_append.mp hx with l|r
    · obtain ⟨y,hy,ay,xy,z⟩ := P.link w hw inj a x l
      have ax := (P.part a).subset l
      exact ⟨y,List.mem_append_left _ hy,ay,xy,z.of_same
        (join_left inj (dis x ax))
        (join_left inj (fun f => dis y (P.sub.subset hy) (Q.sub.subset f)))⟩
    · obtain ⟨y,hy,ay,xy,z⟩ := Q.link w hw inj a x r
      have ax := (Q.part a).subset r
      exact ⟨y,List.mem_append_right _ hy,ay,xy,z.of_same
        (join_right inj (fun f => dis x f ax))
        (join_right inj (fun f => dis y (P.sub.subset f) (Q.sub.subset hy)))⟩

def fresh (xs : IDs) : Tree := .batch .nil xs 0 0

theorem eval_fresh (f : Test) (xs : IDs) :
    eval f (fresh xs) = ⟨xs.length,0,xs.countP f,0⟩ := by
  have := List.countP_le_length (p:=f) (l:=xs)
  simp only [fresh,eval,act,TwoEndpoints.Counts.mk.injEq]
  omega

theorem fresh_live {w : Weight} {x : Nat} {xs : IDs} (hx : x ∈ xs) :
    (view (fresh xs) w x).live := by
  simp only [View.live,view,eval_fresh]
  have more (ys : IDs) : ys.countP (cheap w (w x)) ≤ ys.countP (cheap w (w x+1)) := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons y ys ih =>
      simp only [List.countP_cons,cheap,decide_eq_true_eq] at *
      split <;> split <;> omega
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  have l := more a; have r := more b
  simp only [List.countP_append,List.countP_cons,cheap,decide_eq_true_eq] at *
  split <;> split <;> omega

theorem singleton {xs : IDs} {b : Pack}
    (h : Local xs b 0) (sort : ∀ w, K w → xs.Pairwise (fun x y => w x ≤ w y)) :
    Plan K (fresh xs) (fresh b.reps) b.pick 1 0 := by
  constructor
  · exact h.sub
  · simpa [fresh,ids] using h.high
  · simpa [size,eval_fresh] using h.low
  · simpa [size,eval_fresh] using h.sub.length_le
  · simp [rank,eval_fresh]
  · exact h.part
  · intro a; simpa [fresh,ids] using h.count a
  · intro w hw j
    simpa only [eval_fresh,Nat.add_zero] using h.scale w (sort w hw) j
  · intro w hw _ a x hx
    obtain ⟨y,hy,ay,xy⟩ := h.link w (sort w hw) a x hx
    refine ⟨y,hy,ay,xy,?_,fun _ => .inr (fresh_live ((h.part a).subset hx))⟩
    simp [View.rej,view,eval_fresh]


private theorem size_pop (s : Tree) (k j : Nat) :
    size (.batch s [] k j) = size s-k-j := by simp [size,eval,act]

private theorem rank_pop (s : Tree) (k j : Nat) (h : k ≤ size s) :
    rank (.batch s [] k j) = rank s + k := by
  simp [rank,eval,act,live_all,Nat.min_eq_left h]

def trimmed (s t : Tree) (k j : Nat) :=
  Tree.batch t [] (k/4) (size t-k/4-(size s-k-j+3)/4)

theorem Plan.trim_fixed (P : Plan K s t pick g p) (k j : Nat) (ok : k ≤ size s) :
    Plan K (.batch s [] k j) (trimmed s t k j) pick g (p+1) := by
  let n := size s-k-j
  let m := size t-k/4-(n+3)/4
  have a := P.covers
  have cap : size t - k/4 - m = (size s - k - j + 3)/4 := by unfold m n; omega
  have fit : k/4 ≤ size t := by omega
  change Plan K _ (.batch t [] (k/4) m) _ _ _
  constructor
  · simpa only [ids,List.append_nil] using P.sub
  · simpa only [ids,List.append_nil] using P.high
  · rw [size_pop,size_pop,cap]; omega
  · rw [size_pop,size_pop,cap]; omega
  · rw [rank_pop _ _ _ ok,rank_pop _ _ _ fit]
    have := P.pops
    omega
  · intro b; simpa only [ids,List.append_nil] using P.part b
  · intro b; simpa only [ids,List.append_nil] using P.count b
  · intro w hw z
    have := P.scale w hw z
    simp only [eval,act,size_eq,List.length_nil,List.countP_nil,Nat.add_zero,cap]
    omega
  · intro w hw inj b x hx
    obtain ⟨y,hy,by',xy,pr⟩ := P.link w hw inj b x hx
    refine ⟨y,List.mem_append_left _ hy,by',xy,pop pr xy (P.scale w hw) cap⟩

theorem Plan.trim (P : Plan K s t pick g p) (k j : Nat) (ok : k ≤ size s) :
    ∃ t', Plan K (.batch s [] k j) t' pick g (p+1) := by
  exact ⟨_,P.trim_fixed k j ok⟩

theorem normalize (s : Tree) (xs : IDs) (k j : Nat) (f : Test) :
    eval f (.batch (.join s (fresh xs)) [] (min k (size s + xs.length)) j) =
    eval f (.batch s xs k j) := by
  have a := live_le f s
  have b := List.countP_le_length (l:=xs) (p:=f)
  simp only [eval,eval_fresh,act,plus,TwoEndpoints.Counts.mk.injEq,size_eq,List.countP_nil,
    List.length_nil]
  omega

/-- Reuse the local arrival order produced by batching. The secondary
output maps a rejection mask on the sample to the marked original labels.
No weight queries are needed, even for the sample's maximum-pop counts. -/
def prepare : Tree → Tree × (Test → IDs)
  | .nil => (.nil, fun _ => [])
  | .join a b =>
    let l := prepare a
    let r := prepare b
    (.join l.1 r.1, fun ans => l.2 ans ++ r.2 ans)
  | .batch a xs k j =>
    let child := prepare a
    let b := packet xs
    let t := Tree.join child.1 (fresh b.reps)
    let u := Tree.join a (fresh xs)
    (trimmed u t (min k (size a + xs.length)) j, fun ans => child.2 ans ++ b.pick ans)

theorem prepare_spec (s : Tree) (nd : (ids s).Nodup) (sort : Sorted K s) :
    Plan K s (prepare s).1 (prepare s).2 (cost s) (cost s) := by
  induction s with
  | nil =>
    constructor <;> simp [prepare,ids,eval,size,rank,cost,span]
  | join a b ia ib =>
    obtain ⟨l,r,_⟩ := List.nodup_append.mp nd
    exact (ia l sort.1).join (ib r sort.2) nd
  | batch a xs k j ih =>
    obtain ⟨l,_,_⟩ := List.nodup_append.mp nd
    have Q := (ih l sort.1).join (singleton (packet_spec xs) sort.2) nd
    have ok : min k (size a + xs.length) ≤ size (.join a (fresh xs)) := by
      simp only [size,eval,plus,eval_fresh]; exact Nat.min_le_right _ _
    refine (Q.trim_fixed _ j ok).cast ?_ (normalize a xs k j)
    simp [ids,fresh]

theorem build (s : Tree) (nd : (ids s).Nodup) (sort : Sorted K s) :
    ∃ t pick, Plan K s t pick (cost s) (cost s) :=
  ⟨_,_,prepare_spec s nd sort⟩

end LinearMatroid.Two.Sample
