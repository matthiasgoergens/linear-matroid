import LinearMatroid.TwoExchange
import LinearMatroid.TwoCore

/-!
Compile lower and upper quotas into two-ended heap batches without looking
at weights. The proof keeps the accepted and rejected labels as witnesses,
plus a live bag whose arbitrary subsets extend the accepted set feasibly.

The comparison with any feasible rival consists of two inequalities at
every threshold. The accepted bag contains at most as many cheap items
as the rival. The accepted and live bags together contain at least as
many expensive items as the rival. At prescribed root cardinality the
live bag is empty, so the result is simultaneously optimal at all thresholds.
-/
namespace LinearMatroid.TwoCompile
open Offline TwoExchange

def lower : Tree → Nat
  | .leaf _ => 0
  | .join a b => lower a + lower b
  | .quota l _ a => max l (lower a)

def upper : Tree → Nat
  | .leaf _ => 1
  | .join a b => upper a + upper b
  | .quota _ u a => min u (upper a)

def compile : Tree → Two.Tree
  | .leaf x => .batch .nil [x] 0 0
  | .join a b => .join (compile a) (compile b)
  | .quota l u a => .batch (compile a) [] (upper a-u) (l-lower a)

@[simp] theorem ids_compile (s : Tree) : Two.ids (compile s) = labels s := by
  induction s <;> simp_all [compile,Two.ids,labels]

theorem bounds {s : Tree} {b : Bag} (h : Fits s b) :
    lower s ≤ b.length ∧ b.length ≤ upper s := by
  induction s generalizing b with
  | leaf x => rcases h with rfl|rfl <;> simp [lower,upper]
  | join s t ih jh =>
    obtain ⟨x,y,hx,hy,p⟩ := h
    obtain ⟨lx,ux⟩ := ih hx
    obtain ⟨ly,uy⟩ := jh hy
    rw [p.length_eq,List.length_append,lower,upper]
    omega
  | quota l u s ih =>
    obtain ⟨f,lo,hi⟩ := h
    obtain ⟨a,b⟩ := ih f
    rw [lower,upper]
    omega

theorem size_compile {s : Tree} {b : Bag} (h : Fits s b) :
    Two.size (compile s) = upper s - lower s := by
  unfold Two.size
  induction s generalizing b with
  | leaf x => rfl
  | join s t ih jh =>
    obtain ⟨x,y,hx,hy,_⟩ := h
    have := bounds hx
    have := bounds hy
    simp only [compile,Two.eval,Two.plus,ih hx,jh hy,lower,upper]
    omega
  | quota l u s ih =>
    have z := bounds h.1
    simp only [compile,Two.eval,Two.act,List.length_nil,ih h.1,lower,upper]
    omega

private theorem swap_middle (a b c d : Bag) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  simp only [List.append_assoc]
  exact (List.perm_append_comm_assoc b c d).append_left _

theorem triple (a b c d e f : Bag) :
    ((a ++ b ++ c) ++ (d ++ e ++ f)).Perm ((a ++ d) ++ (b ++ e) ++ (c ++ f)) := by
  have h := (swap_middle a (b++c) d (e++f)).trans ((swap_middle b c e f).append_left _)
  simpa only [List.append_assoc] using h

def cnt (w : Weight) (t : Nat) (xs : Bag) := Sync.low t (xs.map w)

@[simp] theorem cnt_append (w : Weight) (t : Nat) (xs ys : Bag) :
    cnt w t (xs ++ ys) = cnt w t xs + cnt w t ys := by simp [cnt]

theorem cnt_perm {xs ys : Bag} (p : xs.Perm ys) (w : Weight) (t : Nat) :
    cnt w t xs = cnt w t ys := Sync.low_perm (p.map w) t

theorem cnt_le (w : Weight) (t : Nat) (xs : Bag) : cnt w t xs ≤ xs.length := by
  simpa only [cnt,List.length_map] using Sync.low_le t (xs.map w)

/-- A single partition simultaneously answers all threshold queries.
The optional items are in arbitrary order up to permutation. -/
structure Frontier (s : Tree) (w : Weight) (A L D : Bag) : Prop where
  partition : (A ++ L ++ D).Perm (labels s)
  mandatory : A.length = lower s
  possible : A.length + L.length = upper s
  free : ∀ c, c.Sublist L → Fits s (A ++ c)
  evaluation : ∀ t, Two.eval (cheap w t) (compile s) =
    ⟨L.length,cnt w t D,cnt w t L,cnt w t A⟩
  comparison : ∀ b, Fits s b → ∀ t,
    cnt w t A ≤ cnt w t b ∧ b.length + cnt w t A + cnt w t L ≤ cnt w t b + upper s

theorem join {s u : Tree} {w : Weight} {a b c d e f : Bag}
    (h : Frontier s w a b c) (g : Frontier u w d e f) :
    Frontier (.join s u) w (a++d) (b++e) (c++f) := by
  refine ⟨(triple ..).symm.trans (h.partition.append g.partition),?_,?_,?_,?_,?_⟩
  · simp [h.mandatory,g.mandatory,lower]
  · have := h.possible
    have := g.possible
    simp only [List.length_append,upper]; omega
  · intro z sub
    obtain ⟨x,y,rfl,hx,hy⟩ := List.sublist_append_iff.mp sub
    exact ⟨_,_,h.free x hx,g.free y hy,swap_middle ..⟩
  · intro t
    simp only [compile, Two.eval,h.evaluation,g.evaluation,Two.plus,
      List.length_append,cnt_append]
  · intro z hz t
    obtain ⟨x,y,hx,hy,p⟩ := hz
    have := h.comparison x hx t
    have := g.comparison y hy t
    rw [p.length_eq,cnt_perm p]
    simp only [upper,List.length_append,cnt_append]
    omega

theorem leaf (x : Nat) (w : Weight) : Frontier (.leaf x) w [] [x] [] := by
  refine ⟨.refl _,rfl,rfl,?_,?_,?_⟩
  · intro c sub
    by_cases e : c = []
    · exact .inl e
    · have n := sub.length_le
      have p : 0 < c.length := List.length_pos_iff.mpr e
      exact .inr (sub.eq_of_length (by simpa using Nat.le_antisymm (show c.length ≤ 1 from n) p))
  · intro t
    simp only [compile,Two.eval,Two.act,cnt,List.countP_cons,cheap,List.countP_nil,
      List.length_cons,List.length_nil,List.map_cons,List.map_nil,Sync.low_nil,Sync.low_cons]
    by_cases h : w x < t <;> simp [h]
  · intro b hb t
    rcases hb with rfl|rfl <;> simp [cnt,upper] <;> split <;> omega

end LinearMatroid.TwoCompile

namespace LinearMatroid.TwoCompile
open Offline TwoExchange

/-- The first k live items become rejections. The middle m stay live.
Everything after those two segments becomes compulsory. -/
private theorem slice (w : Weight) (l : Bag) (k m : Nat) (ok : k+m ≤ l.length) :
    ∃ d v a : Bag, (d ++ (v ++ a)).Perm l ∧
      v.length = m ∧ a.length = l.length-k-m ∧
      ∀ t, cnt w t d = min k (cnt w t l) ∧
        cnt w t v = min m (cnt w t l-k) ∧ cnt w t a = cnt w t l-k-m := by
  let le := fun x y => decide (w x ≤ w y)
  let z := l.mergeSort le
  have p : z.Perm l := List.mergeSort_perm _ _
  have s : (z.map w).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact (List.pairwise_mergeSort (le:=le) (by intros; simp [le] at *; omega)
      (by intros; simp [le] at *; omega) l).imp (by simp [le])
  refine ⟨z.take k, (z.drop k).take m, (z.drop k).drop m,
    by rw [List.take_append_drop,List.take_append_drop]; exact p,?_,?_,?_⟩
  · simp [p.length_eq]; omega
  · simp [p.length_eq]; omega
  · intro t
    have e : cnt w t (z.take k) = min k (cnt w t l) := by
      rw [← cnt_perm p, cnt,cnt,List.map_take,Sync.low_take _ _ s]
    have h : cnt w t (z.take k) + cnt w t (z.drop k) = cnt w t l := by
      rw [← cnt_append,List.take_append_drop,cnt_perm p]
    have f : cnt w t ((z.drop k).take m) = min m (cnt w t (z.drop k)) := by
      rw [cnt,cnt,List.map_take,List.map_drop,Sync.low_take _ _ s.drop]
    have j : cnt w t ((z.drop k).take m) + cnt w t ((z.drop k).drop m) =
        cnt w t (z.drop k) := by rw [← cnt_append,List.take_append_drop]
    omega

theorem arrange {a b c d v r : Bag} (p : (d ++ (v ++ r)).Perm b) :
    ((a ++ r) ++ v ++ (c ++ d)).Perm (a ++ b ++ c) := by
  have l : (r ++ (v ++ (c ++ d))).Perm (b ++ c) := by
    have h := ((List.perm_append_comm (l₁:=r) (l₂:=v)).append
      (List.perm_append_comm (l₁:=c) (l₂:=d)))
    have g := (List.perm_append_comm (l₁:=v ++ r) (l₂:=d)).trans p
    have eq := h.trans (by
      rw [←List.append_assoc]
      exact g.append_right c : ((v++r) ++ (d++c)).Perm (b++c))
    simpa only [List.append_assoc] using eq
  simpa only [List.append_assoc] using l.append_left a

theorem tighten {s : Tree} {w : Weight} {a b c : Bag} (h : Frontier s w a b c)
    (l u : Nat) (ok : max l (lower s) ≤ min u (upper s)) :
    ∃ A L D, Frontier (.quota l u s) w A L D := by
  let k := upper s - u
  let j := l - lower s
  let m := b.length - k - j
  have lo := h.mandatory
  have hi := h.possible
  have fits : k + j ≤ b.length := by dsimp [k,j]; omega
  obtain ⟨d,v,r,p,lv,lr,counts⟩ := slice w b k m (by dsimp [m]; omega)
  refine ⟨a++r,v,c++d,(arrange p).trans h.partition,?_,?_,?_,?_,?_⟩
  · rw [List.length_append,lower]
    dsimp [k,m,j] at *
    omega
  · rw [List.length_append,upper]
    dsimp [k,m,j] at *
    omega
  · intro z sub
    have tmp : (z++r).Sublist (d ++ (v++r)) :=
      (sub.append_right _).trans (List.sublist_append_right _ _)
    obtain ⟨z',pp,ss⟩ := List.exists_perm_sublist tmp p
    have perm : ((a ++ r) ++ z).Perm (a ++ z') := by
      rw [List.append_assoc]
      exact (List.perm_append_comm.trans pp.symm).append_left _
    have len := sub.length_le
    refine ⟨fits_perm (h.free _ ss) perm,?_⟩
    simp only [List.length_append]
    dsimp [k,m,j] at *
    omega
  · intro t
    obtain ⟨e₁,e₂,e₃⟩ := counts t
    simp only [compile,Two.eval,Two.act,h.evaluation,cnt_append,List.length_nil,
      List.countP_nil,Nat.add_zero,e₁,e₂,e₃,lv,m,k,j]
  · intro y hy t
    obtain ⟨f,yl,yu⟩ := hy
    obtain ⟨ca,cb⟩ := h.comparison y f t
    obtain ⟨_,cv,cr⟩ := counts t
    rw [cnt_append,upper]
    have eq : k + m + max l (lower s) = upper s := by dsimp [m,k,j]; omega
    have eq2 : k + min u (upper s) = upper s := by dsimp [k]; omega
    have ry := bounds f
    omega

theorem frontier {s : Tree} {b : Bag} (h : Fits s b) (w : Weight) :
    ∃ A L D, Frontier s w A L D := by
  induction s generalizing b with
  | leaf x => exact ⟨_,_,_,leaf x w⟩
  | join s u ih jh =>
    obtain ⟨x,y,hx,hy,_⟩ := h
    obtain ⟨_,_,_,l⟩ := ih hx
    obtain ⟨_,_,_,r⟩ := jh hy
    exact ⟨_,_,_,join l r⟩
  | quota l u s ih =>
    obtain ⟨_,_,_,g⟩ := ih h.1
    have e := bounds h
    exact tighten g l u (Nat.le_trans e.1 e.2)

end LinearMatroid.TwoCompile

namespace LinearMatroid.TwoCompile
open Offline TwoExchange Decision

def fixed (s : Tree) (k : Nat) : Two.Tree := compile (.quota k k s)

@[simp] theorem ids_fixed (s : Tree) (k : Nat) : Two.ids (fixed s k) = labels s :=
  ids_compile (.quota k k s)

theorem closed {s : Tree} {k : Nat} {b : Bag} (h : Basis s k b) :
    Two.size (fixed s k) = 0 := by
  have f : Fits (.quota k k s) b := ⟨h.1,Nat.le_of_eq h.2.symm,Nat.le_of_eq h.2⟩
  rw [fixed,size_compile f,lower,upper]
  omega

def Optimal (s : Tree) (k : Nat) (w : Weight) (a : Bag) :=
  Basis s k a ∧ ∀ b, Basis s k b →
    (b.map w).sum ≤ (a.map w).sum ∧
    ∀ t, Quota.above t (b.map w) ≤ Quota.above t (a.map w)

theorem member {w : Weight} (inj : injective w) (x : Nat) (d : Bag) :
    cnt w (w x) d < cnt w (w x+1) d ↔ x ∈ d := by
  unfold cnt
  rw [Sync.low_succ,Nat.lt_add_right_iff_pos,List.count_pos_iff,List.mem_map]
  exact ⟨fun ⟨y,hy,e⟩ => inj y x e ▸ hy,fun hx => ⟨x,hx,rfl⟩⟩

private theorem extract {s : Tree} {w : Weight} {a d : Bag} {f : Test}
    (h : Frontier s w a [] d) (nd : (labels s).Nodup) (inj : injective w)
    (answer : ∀ x ∈ labels s, f x = true ↔ Two.hit w (compile s) x) :
    ((labels s).filter (fun x => !f x)).Perm a := by
  have p : (a++d).Perm (labels s) := by simpa using h.partition
  have dis := (List.nodup_append.mp (p.nodup_iff.mpr nd)).2.2
  have e (x : Nat) (hx : x ∈ labels s) : f x = true ↔ x ∈ d := by
    rw [answer x hx,Two.hit,h.evaluation,h.evaluation]
    exact member inj x d
  have ha : a.filter (fun x => !f x) = a := by
    apply List.filter_eq_self.mpr
    intro x hx
    have ne : x ∉ d := fun hd => dis x hx x hd rfl
    have z := e x (p.subset (List.mem_append_left _ hx))
    simpa using (mt z.mp ne)
  have hd : d.filter (fun x => !f x) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hx
    have z := (e x (p.subset (List.mem_append_right _ h₁))).mpr h₁
    simp [z] at h₂
  have r := p.symm.filter (fun x => !f x)
  rwa [List.filter_append,ha,hd,List.append_nil] at r

theorem exact_optimal {s : Tree} {k : Nat} {w : Weight} {f : Test}
    (nd : (labels s).Nodup) (feasible : ∃ b, Basis s k b) (inj : injective w)
    (answer : ∀ x ∈ labels s, f x = true ↔ Two.hit w (fixed s k) x) :
    Optimal s k w ((labels s).filter (fun x => !f x)) := by
  obtain ⟨b,hb⟩ := feasible
  have h : Fits (.quota k k s) b := ⟨hb.1,Nat.le_of_eq hb.2.symm,Nat.le_of_eq hb.2⟩
  obtain ⟨a,l,d,r⟩ := frontier h w
  have hl := r.mandatory
  have hu := r.possible
  rw [lower] at hl
  rw [upper] at hu
  have ne : l = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst l
  have p := extract r nd inj answer
  rw [labels] at p
  have fA : Fits (.quota k k s) a := by simpa using r.free [] (.refl _)
  have ple := p.length_eq
  refine ⟨⟨fits_perm fA.1 p, by omega⟩,fun y hy => ?_⟩
  have dom (t : Nat) : Quota.above t (y.map w) ≤
      Quota.above t (((labels s).filter (fun x => !f x)).map w) := by
    have rival : Fits (.quota k k s) y := ⟨hy.1,Nat.le_of_eq hy.2.symm,Nat.le_of_eq hy.2⟩
    have e := (r.comparison y rival t).1
    rw [Quota.above,Quota.above,List.length_map,List.length_map,hy.2,Sync.low_perm (p.map w)]
    unfold cnt at e
    omega
  exact ⟨Quota.score_le dom,dom⟩

private theorem decode {xs ys : IDs} (h : ys ⊆ xs) (w : Weight) (t : Nat) :
    Quota.above (t * factor xs) (ys.map (encode xs w)) = Quota.above t (ys.map w) := by
  unfold Quota.above
  simp only [List.length_map]
  have le : Sync.low (t * factor xs) (ys.map (encode xs w)) = Sync.low t (ys.map w) := by
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      simp only [List.map_cons,Sync.low_cons,before w (h (by simp : x ∈ x :: ys)),
        ih (fun y hy => h (by simp [hy]))]
  rw [le]

theorem optimal {s : Tree} {k : Nat} {w : Weight} {f : Test}
    (nd : (labels s).Nodup) (feasible : ∃ b, Basis s k b)
    (answer : ∀ x ∈ labels s, f x = true ↔ Two.hit (encode (labels s) w) (fixed s k) x) :
    Optimal s k w ((labels s).filter (fun x => !f x)) := by
  have h := exact_optimal nd feasible (strict _ _) answer
  refine ⟨h.1,fun y hy => ?_⟩
  have dom (t : Nat) : Quota.above t (y.map w) ≤
      Quota.above t (((labels s).filter (fun x => !f x)).map w) := by
    have r := (h.2 y hy).2 (t * factor (labels s))
    rwa [decode (distinct hy.1 nd).1,decode (distinct h.1.1 nd).1] at r
  exact ⟨Quota.score_le dom,dom⟩

def complement : Code → Code
  | .answer a => .answer (fun x => !a x)
  | .ask x y l r => .ask x y (complement l) (complement r)

private theorem correct {c : Code} {xs : IDs} (loc : localTo xs c) :
    localTo xs (complement c) ∧ depth (complement c) = depth c ∧
    ∀ w, execute w (complement c) = (fun x => !(execute w c x)) := by
  induction c with
  | answer a => exact ⟨trivial,rfl,fun _ => rfl⟩
  | ask x y l r il ir =>
    obtain ⟨hx,hy,hl,hr⟩ := loc
    obtain ⟨a,b,d⟩ := il hl
    obtain ⟨j,m,n⟩ := ir hr
    refine ⟨⟨hx,hy,a,j⟩,by simp [complement,depth,b,m],fun w => ?_⟩
    rw [complement,execute,execute,d,n]
    split <;> rfl

/-- Instantiates any uniform constant C for empty-output double-ended
heap trees. The output mask directly indicates the selected labels. -/
theorem of_solver (C : Nat) (solve : ∀ s : Two.Tree, (Two.ids s).Nodup → Two.size s = 0 →
    Can injective (Two.Exact s) (C*(Two.ids s).length))
    (s : Tree) (k : Nat) (nd : (labels s).Nodup) (feasible : ∃ b, Basis s k b) :
    ∃ c, localTo (labels s) c ∧ depth c ≤ C*(labels s).length ∧
      ∀ w, Optimal s k w ((labels s).filter (execute w c)) := by
  obtain ⟨b,hb⟩ := feasible
  have h := solve (fixed s k) (by simpa) (closed hb)
  unfold Two.Exact at h
  rw [ids_fixed] at h
  obtain ⟨c,l,d,r⟩ := realize (xs:=labels s)
    (R:=fun v a => ∀ x ∈ labels s, a x = true ↔ Two.hit v (fixed s k) x) h
  obtain ⟨e,p,run⟩ := correct l
  refine ⟨complement c,e,by rwa [p],fun w => ?_⟩
  rw [run]
  exact optimal nd ⟨b,hb⟩ (r w (strict _ _))

end LinearMatroid.TwoCompile
