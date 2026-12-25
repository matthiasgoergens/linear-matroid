import LinearMatroid.IndexedGraph
import LinearMatroid.ComponentMinor
import LinearMatroid.WordOrder

namespace LinearMatroid.Runnable.IndexedGraph
open ExchangeCuts PrefixClasses ClientGeometry
variable {r : List Nat → Nat} {E B C L g : List Nat} {W : Nat → List Bool} {H d : Nat}

/-- Every live exchange is a global exchange. All live labels
share the bits already read. -/
structure Live (r : List Nat → Nat) (E B : List Nat) (W : Nat → List Bool)
    (C L : List Nat) (d : Nat) : Prop where
  sub : L ⊆ E
  nd : L.Nodup
  same : ∀ x ∈ L, ∀ y ∈ L, (W x).take d = (W y).take d
  basis : ∃ D, Basis r C L D ∧ ∀ x y, Exchange r C L D x y → Exchange r [] E B x y

private theorem liftList (sub : g ⊆ E) (nd : g.Nodup) :
    ∃ l : List (Fin E.length), l.Nodup ∧ l.map E.get = g := by
  induction g with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons x g ih =>
    obtain ⟨out, rest⟩ := List.nodup_cons.mp nd
    obtain ⟨hx, sg⟩ := List.cons_subset.mp sub
    obtain ⟨i, _, hi⟩ := idx E hx
    obtain ⟨l, hn, eq⟩ := ih sg rest
    refine ⟨i :: l, List.nodup_cons.mpr ⟨?_,hn⟩, by rw [List.map_cons,hi,eq]⟩
    intro mem
    apply out
    rw [← eq]
    exact List.mem_map.mpr ⟨i,mem,hi⟩

theorem asks (ndE : E.Nodup) (law : Lawful r) (sub : B ⊆ E) (a : Input (graph r E) H)
    (ab : a.basis = color E B) (aw : ∀ i, a.W i = W (E.get i))
    (live : Live r E B W C L d) (lt : d < H) (hg : g ∈ components r C L)
    (ng : g.Nodup) (sg : g ⊆ L) (big : H < g.length) :
    ∀ x ∈ g, ∃ i, index E x = some i ∧ a.W i = W x ∧ a.asked d i := by
  intro x hx
  obtain ⟨i, hi, ix⟩ := idx E (live.sub (sg hx))
  obtain ⟨l, nd, eq⟩ := liftList (List.Subset.trans sg live.sub) ng
  refine ⟨i, hi, (aw i).trans (congrArg W ix), lt, l, nd, ?_, ?_⟩
  · rw [← eq,List.length_map] at big
    exact big
  intro j hj P good
  have hy : E.get j ∈ g := eq ▸ List.mem_map.mpr ⟨j,hj,rfl⟩
  let p := fun z => ((index E z).map P).getD false
  obtain ⟨D, base, upward⟩ := live.basis
  have const := (components_basis law base p).mpr
  have flat : ∀ u v, Exchange r C L D u v → p u = p v := by
    intro u v ex
    have hu := base.1 ex.1
    have hv := ex.2.1
    obtain ⟨k, hk, ku⟩ := idx E (live.sub hu)
    obtain ⟨m, hm, mv⟩ := idx E (live.sub hv)
    have h : P k = P m := by
      apply good (k,m)
      constructor
      · rw [ab,edge law sub]
        simp only [ku,mv]
        exact upward u v ex
      · simp only [MaskSpan.inside, aw, ku, mv]
        exact live.same u hu v hv
    simp only [p,hk,hm,Option.map_some,Option.getD_some,h]
  have equal := const flat g hg x hx (E.get j) hy
  obtain ⟨k,hk,eqk⟩ := idx E (live.sub (sg hy))
  have kj : k = j := by
    apply Fin.ext
    change E[k.val] = E[j.val] at eqk
    rw [← ndE.idxOf_getElem k.val k.isLt, eqk, ndE.idxOf_getElem]
  rw [kj] at hk
  simpa only [p, hi, hk, Option.map_some, Option.getD_some] using equal

private theorem sameNext (len : ∀ z, (W z).length = H) (lt : d < H)
    {x y : Nat} (prev : (W x).take d = (W y).take d)
    (bit : (W x).getD d false = (W y).getD d false) :
    (W x).take (d+1) = (W y).take (d+1) := by
  have l (z) : d < (W z).length := by rw [len]; exact lt
  rw [List.take_succ_eq_append_getElem (l x), List.take_succ_eq_append_getElem (l y), prev]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (l _),
    Option.getD_some] at bit
  rw [bit]

theorem descend (law : Lawful r) (len : ∀ z, (W z).length = H)
    (ord : ∀ x y, Exchange r [] E B x y →
      SplitCode.suffix E.length (W x) ≤ SplitCode.suffix E.length (W y))
    (live : Live r E B W C g d) (lt : d < H) :
    Live r E B W C (sides W d g).1 (d+1) ∧
    Live r E B W ((sides W d g).1 ++ C) (sides W d g).2 (d+1) := by
  let p := fun x => !(W x).getD d false
  let q := fun x => !p x
  obtain ⟨D,base,upward⟩ := live.basis
  have tightG := (tight law base p).mpr
  have closed : ∀ x y, Exchange r C g D x y → p y = true → p x = true := by
    intro x y ex
    have hx := base.1 ex.1
    have hy := ex.2.1
    simp only [p,Bool.not_eq_true']
    exact SplitCode.bitOrder (List.length_pos_of_mem (live.sub hx))
      ((len x).trans (len y).symm) (by rw [len]; exact lt) (live.same _ hx _ hy)
      (ord x y (upward _ _ ex))
  have t := tightG closed
  obtain ⟨left,right⟩ := children law base t
  have sidesEq : sides W d g = (g.filter p, g.filter q) := by simp [sides,q,p]
  rw [sidesEq]
  have small (f : Nat → Bool) : g.filter f ⊆ E :=
    fun _ h => live.sub (List.mem_filter.mp h).1
  constructor
  · refine ⟨small p, List.Pairwise.filter p live.nd, ?_, _, left, ?_⟩
    · intro x hx y hy
      obtain ⟨mx,px⟩ := List.mem_filter.mp hx
      obtain ⟨my,py⟩ := List.mem_filter.mp hy
      apply sameNext len lt (live.same _ mx _ my)
      simp [p] at px py
      exact px.trans py.symm
    · exact fun x y ex => upward _ _ ((lowEdges law base t x y).mp ex).1
  · refine ⟨small q, List.Pairwise.filter q live.nd, ?_, _, right, ?_⟩
    · intro x hx y hy
      obtain ⟨mx,px⟩ := List.mem_filter.mp hx
      obtain ⟨my,py⟩ := List.mem_filter.mp hy
      apply sameNext len lt (live.same _ mx _ my)
      simp only [q,p,Bool.not_not] at px py
      exact px.trans py.symm
    · exact fun x y ex => upward _ _ ((highEdges law base t x y).mp ex).1

theorem geometry (law : Lawful r) (nd : E.Nodup) (H : Nat) :
    Geometry r E H (graph r E) (index E) := by
  intro W len
  obtain ⟨B,base,ord,a,ab,aw⟩ := inputs law E W len
  refine ⟨a, Live r E B W, ⟨fun _ h => h,nd,by simp,B,base,fun _ _ e => e⟩, ?_⟩
  intro C L d live lt g hg big
  obtain ⟨D,b,upward⟩ := live.basis
  obtain ⟨sg, ng, F, fb, lift⟩ := componentMinor law live.nd b hg
  refine ⟨asks nd law base.1 a ab aw live lt hg ng sg big, ?_⟩
  exact descend law len ord ⟨List.Subset.trans sg live.sub, ng,
    fun x hx y hy => live.same x (sg hx) y (sg hy),
    F, fb, fun x y e => upward x y (lift x y e)⟩ lt

end LinearMatroid.Runnable.IndexedGraph

namespace LinearMatroid.Runnable
open ClientIndex

/-- The actual simulator loop for every matroid rank. The only
comparisons charged here are those after the anchors have been
sorted and before terminal sorts or certificate evaluation. -/
theorem split_play_lawful {r : List Nat → Nat} (law : Lawful r)
    (w : Nat → Nat) (lt : Nat → Nat → Bool)
    (ord : ∀ x y, lt x y = decide (w x < w y)) (anchors : List Nat)
    (sorted : anchors.Pairwise (fun a b => w a ≤ w b))
    {E : List Nat} (nd : E.Nodup) (f : Forced)
    {k : Nat} (large : heightOf anchors.length < 2^k) :
    2 * (((play (simAsk (candidates r E f (heightOf anchors.length)) anchors
              (heightOf anchors.length) f)
            (tree r E f (heightOf anchors.length))).run ⟨initial E f, 0⟩).cost lt)
      ≤ 15 * (6+k) * E.length + 24 := by
  have bound := ClientGeometry.comparison_bound w lt ord anchors sorted f nd
    (IndexedGraph.geometry law nd _) large
  rw [Nat.mul_assoc, Nat.add_mul, Nat.mul_comm k]
  omega

theorem scripts_lawful {r : List Nat → Nat} (law : Lawful r)
    {E : List Nat} (nd : E.Nodup) (f : Forced)
    {H k : Nat} (large : H < 2^k) :
    (scripts (tree r E f H)).length ≤ 2^(5*E.length + E.length*k) :=
  scripts_count _ _ (ClientGeometry.model (IndexedGraph.geometry law nd H) nd f) large

end LinearMatroid.Runnable
