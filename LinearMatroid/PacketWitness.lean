import LinearMatroid.Groups
import LinearMatroid.Queries
import LinearMatroid.LaminarPackets

/-!
Local witness construction for 16-element packets. A single order serves
both modes: ascending for winners and descending for losers. The twelfth
position then means rank 12 or rank 5 respectively in increasing order.
Only the first twelve items count towards the threshold bound. The final
five (overlapping at that position) are the labels certified on a hit.
-/
namespace LinearMatroid.LaminarPackets
open Offline

structure Pack where
  main : IDs
  extra : IDs
  pick : Test → IDs

def Pack.sample (p : Pack) := p.main ++ p.extra

/-- Each certificate uses a main hit. The sample and the certificates
use distinct labels whenever the input does. Their order is immaterial. -/
structure Valid (l : Bool) (v : Weight) (xs : IDs) (p : Pack) : Prop where
  packets : p.main.length = xs.length / 16
  extras : p.extra.length = if l then (4*p.main.length + xs.length%16 + 11)/12 else 0
  overhead : 48*p.extra.length ≤ xs.length + 96
  sub : ∃ ys, List.Perm ys xs ∧ p.sample.Sublist ys
  part : ∀ a, ∃ ys, List.Perm ys xs ∧ (p.pick a).Sublist ys
  many : ∀ a, (p.pick a).length = 5 * p.main.countP (hits l a)
  link : ∀ a x, x ∈ p.pick a → ∃ y ∈ p.main, a y = !l ∧
      (if l then v x ≤ v y else v y ≤ v x)
  scale : ∀ t, if l then xs.countP (cheap v t) ≤ 12*p.sample.countP (cheap v t)
             else 12*p.sample.countP (cheap v t) ≤ xs.countP (cheap v t)

private theorem ordered (l : Bool) (w : Weight) (xs : IDs) :
    ∃ ys : IDs, ys.Perm xs ∧ ∀ v, agrees w v xs → ys.Pairwise (rel l v) := by
  let le := fun x y => if l then decide (w y ≤ w x) else decide (w x ≤ w y)
  have h : (xs.mergeSort le).Pairwise (rel l w) := by
    have hp := List.pairwise_mergeSort (le := le)
      (by intros; cases l <;> simp [le] at * <;> omega)
      (by intros; cases l <;> simp [le] <;> omega) xs
    unfold rel; cases l <;> simpa [le] using hp
  have perm := List.mergeSort_perm xs le
  refine ⟨_,perm,fun v a => ?_⟩
  refine List.Pairwise.imp_of_mem ?_ h
  intro x y hx hy r
  have ax := a x (perm.subset hx) y (perm.subset hy)
  have ay := a y (perm.subset hy) x (perm.subset hx)
  cases l <;> simp [rel] at * <;> omega

private theorem select (l : Bool) (w : Weight) (xs : IDs) (sz : xs.length = 16) :
    ∃ b : IDs, ∃ r : Nat, ∃ c : IDs,
      (b ++ r :: c).Perm xs ∧ b.length = 11 ∧ c.length = 4 ∧
      ∀ v, agrees w v xs →
        (∀ x ∈ b ++ [r], rel l v x r) ∧ (∀ x ∈ r :: c, rel l v r x) := by
  obtain ⟨ys,p,h⟩ := ordered l w xs
  let b := ys.take 11
  have hl := p.length_eq
  have len : b.length = 11 := by simp [b]; omega
  have cut : b ++ ys.drop 11 = ys := List.take_append_drop _ _
  cases e : ys.drop 11 with
  | nil => rw [e,List.append_nil] at cut; rw [cut] at len; omega
  | cons r c =>
    rw [e] at cut
    have le := congrArg List.length cut
    simp only [List.length_append,List.length_cons] at le
    refine ⟨b,r,c,by rw [cut]; exact p,len,by omega,?_⟩
    intro v hv
    have hv' := h v hv
    rw [←cut,List.pairwise_append,List.pairwise_cons] at hv'
    constructor
    · intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact hv'.2.2 x hx r (by simp)
      · simp at hx; subst x; simp [rel]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · simp [rel]
      · exact hv'.2.1.1 x hx

private theorem chunk_scale (l : Bool) (v : Weight) (b : IDs) (r : Nat)
    (n : b.length = 11) (h : ∀ x ∈ b ++ [r], rel l v x r) (t : Nat) :
    if l then (b ++ [r]).countP (cheap v t) ≤ 12 * (if cheap v t r then 1 else 0)
    else 12 * (if cheap v t r then 1 else 0) ≤ (b ++ [r]).countP (cheap v t) := by
  cases l
  · by_cases e : v r < t
    · have all : (b++[r]).countP (cheap v t) = (b++[r]).length := List.countP_eq_length.mpr (by
        intro x hx
        have := h x hx
        simp [cheap,rel] at *; omega)
      rw [all]; simp [n,e,cheap]
    · simp [cheap,e]
  · by_cases e : v r < t
    · have he := List.countP_le_length (l:=b++[r]) (p:=cheap v t)
      simp [cheap,e,n] at *; omega
    · have he : (b++[r]).countP (cheap v t) = 0 := List.countP_eq_zero.mpr (by
        intro x hx
        have := h x hx
        simp [cheap,rel] at *; omega)
      rw [he]; simp

private structure Deck where
  body : IDs
  pool : IDs
  main : IDs
  pick : Test → IDs

private structure Ready (l : Bool) (v : Weight) (xs : IDs) (p : Deck) : Prop where
  sz : xs.length = 16*p.main.length + xs.length%16
  rest : p.pool.length = 4*p.main.length + xs.length%16
  perm : (p.body ++ p.pool).Perm xs
  sub : p.main.Sublist p.body
  part : ∀ a, ∃ ys, List.Perm ys xs ∧ (p.pick a).Sublist ys
  many : ∀ a, (p.pick a).length = 5 * p.main.countP (hits l a)
  link : ∀ a x, x ∈ p.pick a → ∃ y ∈ p.main, a y = !l ∧ rel l v y x
  scale : ∀ t, if l then p.body.countP (cheap v t) ≤ 12*p.main.countP (cheap v t)
             else 12*p.main.countP (cheap v t) ≤ p.body.countP (cheap v t)

private theorem shuffle (b c u d : IDs) :
    ((b++u)++(c++d)).Perm ((b++c)++(u++d)) := by
  rw [List.append_assoc,List.append_assoc b c,←List.append_assoc u c,←List.append_assoc c u]
  exact List.Perm.append_left b (List.perm_append_comm.append_right d)

private def Local (n : Nat) (w v : Weight) (xs : IDs) : Prop :=
  ∀ j : Nat, agrees w v ((xs.drop (n*j)).take n)

private theorem local_all {n : Nat} {w v : Weight} {xs : IDs}
    (a : agrees w v xs) : Local n w v xs := by
  intro j x hx y hy
  exact a x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    y (List.mem_of_mem_drop (List.mem_of_mem_take hy))

private theorem local_cut {n : Nat} {w v : Weight} {xs : IDs} :
    Local n w v xs ↔ agrees w v (xs.take n) ∧ Local n w v (xs.drop n) := by
  unfold Local
  constructor
  · intro h
    refine ⟨by simpa using h 0,fun j => ?_⟩
    simpa only [List.drop_drop,Nat.mul_succ,Nat.add_comm] using h (j+1)
  · rintro ⟨a,b⟩ (_|j)
    · simpa using a
    · simpa only [List.drop_drop,Nat.mul_succ,Nat.add_comm] using b j

private theorem queryChunks (n : Nat) (pos : 0 < n) (P : Worlds) (xs : IDs) :
    Can P (fun K => ∀ w v, K w → K v → Local n w v xs) (n*xs.length) := by
  induction xs using WellFounded.induction (measure List.length).wf generalizing P with
  | _ xs ih =>
    by_cases e : xs = []
    · subst xs
      exact .leaf (fun _ _ _ _ => local_all (by simp [agrees]))
    have nz := List.length_pos_iff.mpr e
    let u := xs.take n
    let r := xs.drop n
    have nu : u.length = min n xs.length := List.length_take
    have nr : r.length = xs.length - n := List.length_drop
    have cost : u.length ^ 2 + n*r.length ≤ n*xs.length := by
      have le : u.length ≤ n := by omega
      rw [Nat.pow_two]
      have h := Nat.mul_le_mul_right u.length le
      apply Nat.le_trans (Nat.add_le_add_right h (n*r.length))
      rw [←Nat.mul_add,show u.length + r.length = xs.length by omega]
      exact Nat.le_refl _
    have he : Residual.keys (u.map some) = u := by
      clear nu cost
      induction u with
      | nil => rfl
      | cons x xs ih => simp [ih]
    have q := allPairs P (u.map some)
    rw [he] at q
    apply Can.mono _ cost
    apply q.bind
    intro K _ head
    apply (ih r (by change r.length < xs.length; omega) K).bind (m:=0)
    intro J sub rest
    exact .leaf (fun w v hw hv =>
      local_cut.mpr ⟨head w v (sub w hw) (sub v hv), rest w v hw hv⟩)

private theorem prepare (l : Bool) (w : Weight) (xs : IDs) :
    ∃ p : Deck, ∀ v, Local 16 w v xs → Ready l v xs p := by
  induction xs using WellFounded.induction (measure List.length).wf with
  | _ xs ih =>
    by_cases short : xs.length < 16
    · refine ⟨⟨[],xs,[],fun _ => []⟩, fun v _ => ?_⟩
      constructor
      · simp [Nat.mod_eq_of_lt short]
      · simp [Nat.mod_eq_of_lt short]
      · simp
      · simp
      · exact fun _ => ⟨xs,.refl _,List.nil_sublist _⟩
      · simp
      · simp
      · simp
    let u := xs.take 16
    let r := xs.drop 16
    have eq : u ++ r = xs := List.take_append_drop _ _
    have nu : u.length = 16 := by simp [u]; omega
    have nr : r.length + 16 = xs.length := by simp [r]; omega
    obtain ⟨p,old⟩ := ih r (by change r.length < xs.length; omega)
    obtain ⟨b,y,c,perm,nb,nc,h⟩ := select l w u nu
    refine ⟨⟨(b++[y])++p.body,c++p.pool,y::p.main,
      fun a => if a y = !l then (y::c) ++ p.pick a else p.pick a⟩, ?_⟩
    intro v av
    have H := old v (local_cut.mp av).2
    obtain ⟨before,after⟩ := h v (local_cut.mp av).1
    constructor
    · simp only [List.length_cons]; have := H.sz; omega
    · simp only [List.length_cons,List.length_append]; have := H.rest; omega
    · apply (shuffle (b++[y]) c p.body p.pool).trans
      rw [←eq]
      exact (by simpa using perm : ((b++[y])++c).Perm u).append H.perm
    · exact (List.singleton_sublist.mpr (show y ∈ b++[y] by simp)).append H.sub
    · intro a
      obtain ⟨ys,pe,sub⟩ := H.part a
      refine ⟨(b++y::c)++ys,by rw [←eq]; exact perm.append pe,?_⟩
      dsimp
      split
      · exact (List.sublist_append_right b (y::c)).append sub
      · exact sub.trans (List.sublist_append_right _ _)
    · intro a
      simp only [List.countP_cons,hits,beq_iff_eq]
      have cnt := H.many a
      split <;> (try simp only [List.length_append,List.length_cons]) <;> omega
    · intro a x hx
      change x ∈ (if a y = !l then (y::c) ++ p.pick a else p.pick a) at hx
      by_cases hy : a y = !l
      · rw [ite_eq_left hy,List.mem_append] at hx
        rcases hx with hx|hx
        · exact ⟨y,by simp,hy,after x hx⟩
        · obtain ⟨z,hz,ha,hx⟩ := H.link a x hx
          exact ⟨z,by simp [hz],ha,hx⟩
      · rw [ite_eq_right hy] at hx
        obtain ⟨z,hz,ha,hx⟩ := H.link a x hx
        exact ⟨z,by simp [hz],ha,hx⟩
    · intro t
      have he := chunk_scale l v b y nb before t
      have ht := H.scale t
      simp only [List.countP_append,List.countP_cons] at he ⊢
      cases l <;> simp only [Bool.false_eq_true,ite_true,ite_false] at he ht ⊢ <;> omega

private theorem auxiliaries (w : Weight) (pool : IDs) :
    ∃ extra : IDs, extra.Sublist pool ∧ extra.length = (pool.length+11)/12 ∧
      ∀ v, Local 12 w v pool → ∀ t, pool.countP (cheap v t) ≤ 12*extra.countP (cheap v t) := by
  induction pool using WellFounded.induction (measure List.length).wf with
  | _ xs ih =>
    by_cases empty : xs = []
    · subst xs; exact ⟨[],by simp⟩
    have pos : 0 < xs.length := List.length_pos_iff.mpr empty
    let u := xs.take 12
    let r := xs.drop 12
    have eq : u ++ r = xs := List.take_append_drop _ _
    have nu : u.length = min 12 xs.length := by simp [u]
    have nr : r.length = xs.length - 12 := by simp [r]
    obtain ⟨rs,sub,len,bound⟩ := ih r (by change r.length < xs.length; omega)
    obtain ⟨ys,perm,h⟩ := ordered false w u
    have := perm.length_eq
    cases ys with
    | nil => simp at this; omega
    | cons y ys =>
      refine ⟨y::rs,?_,?_,?_⟩
      · rw [←eq]
        exact (List.singleton_sublist.mpr (perm.subset (by simp : y ∈ y::ys))).append sub
      · rw [List.length_cons]; omega
      intro v av t
      rw [←eq]
      have hv := bound v (local_cut.mp av).2 t
      have hy := (List.pairwise_cons.mp (h v (local_cut.mp av).1)).1
      rw [List.countP_append,List.countP_cons]
      split
      · have := List.countP_le_length (l:=u) (p:=cheap v t)
        omega
      · rename_i hn
        have z : u.countP (cheap v t) = 0 := by
          apply List.countP_eq_zero.mpr
          intro a ha
          rcases List.mem_cons.mp (perm.symm.subset ha) with rfl|ha
          · exact hn
          have e : v y ≤ v a := hy a ha
          simp [cheap] at hn ⊢; omega
        omega

private theorem combine {l : Bool} {v : Weight} {xs : IDs} {p : Deck}
    {extra : IDs} (H : Ready l v xs p) (sub : extra.Sublist p.pool)
    (len : extra.length = (p.pool.length+11)/12)
    (bound : ∀ t, p.pool.countP (cheap v t) ≤ 12*extra.countP (cheap v t)) :
    Valid l v xs ⟨p.main, if l then extra else [], p.pick⟩ := by
  let u := if l then extra else []
  have hs := H.sz
  have hr := H.rest
  have hu : u.length = if l then (4*p.main.length + xs.length%16 + 11)/12 else 0 := by
    cases l <;> simp [u,len,hr]
  constructor
  · dsimp; omega
  · exact hu
  · change 48*u.length ≤ _
    rw [hu]
    split
    · exact aux hs (by omega)
    · omega
  · refine ⟨_,H.perm,H.sub.append ?_⟩
    change u.Sublist p.pool
    cases l
    · exact List.nil_sublist _
    · exact sub
  · exact H.part
  · exact H.many
  · exact H.link
  · intro t
    have hb := H.scale t
    have he := bound t
    rw [← H.perm.countP_eq (cheap v t),List.countP_append,Pack.sample,List.countP_append]
    cases l <;> simp at hb ⊢ <;> omega

/-- Construct both sets of representatives by sorting only small groups.
Full comparison agreement is a sufficient hypothesis for this corollary. -/
theorem packet_witness (l : Bool) (w : Weight) (xs : IDs) :
    ∃ p : Pack, ∀ v, agrees w v xs → Valid l v xs p := by
  obtain ⟨p,h⟩ := prepare l w xs
  obtain ⟨extra,sub,len,bound⟩ := auxiliaries w p.pool
  refine ⟨⟨p.main, if l then extra else [],p.pick⟩,?_⟩
  intro v hv
  have H := h v (local_all hv)
  have hu : agrees w v p.pool := fun x hx y hy =>
    hv x (H.perm.subset (List.mem_append_right _ hx))
      y (H.perm.subset (List.mem_append_right _ hy))
  exact combine H sub len (bound v (local_all hu))

/-- Full decision-tree bound for the local construction on unbounded inputs.
First compare only within original packets. After the pool is known, compare
only within its auxiliary groups. No interpacket ordering is required. -/
theorem packet_queries (l : Bool) (P : Worlds) (xs : IDs) :
    Can P (fun K => ∃ p : Pack, ∀ v, K v → Valid l v xs p) (28*xs.length) := by
  rw [show 28*xs.length = 16*xs.length + 12*xs.length by omega]
  apply (queryChunks 16 (by decide) P xs).bind
  intro K _ local16
  by_cases ex : ∃ w, K w
  · obtain ⟨w,hw⟩ := ex
    obtain ⟨p,h⟩ := prepare l w xs
    have lc := (h w (local16 w w hw hw)).perm.length_eq
    rw [List.length_append] at lc
    have pc := queryChunks 12 (by decide) K p.pool
    apply (pc.mono (show 12*p.pool.length ≤ 12*xs.length by omega)).bind (m:=0)
    intro J sub local12
    apply Can.leaf
    by_cases ey : ∃ y, J y
    · obtain ⟨y,hy⟩ := ey
      obtain ⟨extra,subset,len,bound⟩ := auxiliaries y p.pool
      refine ⟨⟨p.main, if l then extra else [],p.pick⟩,fun v hv => ?_⟩
      exact combine (h v (local16 w v hw (sub v hv))) subset len (bound v (local12 y v hy hv))
    · exact ⟨⟨[],[],fun _ => []⟩,fun v hv => (ey ⟨v,hv⟩).elim⟩
  · exact .leaf ⟨⟨[],[],fun _ => []⟩,fun v hv => (ex ⟨v,hv⟩).elim⟩

theorem Valid.distinct {l : Bool} {v : Weight} {xs : IDs} {p : Pack}
    (h : Valid l v xs p) (nd : xs.Nodup) :
    p.sample.Nodup ∧ ∀ a, (p.pick a).Nodup := by
  obtain ⟨ys,perm,sub⟩ := h.sub
  refine ⟨(perm.nodup_iff.mpr nd).sublist sub,?_⟩
  intro a
  obtain ⟨ys,perm,sub⟩ := h.part a
  exact (perm.nodup_iff.mpr nd).sublist sub

theorem Valid.pops {l : Bool} {v : Weight} {xs : IDs} {p : Pack}
    (h : Valid l v xs p) (t k q r : Nat)
    (carry : if l then q ≤ 12*r else 12*r ≤ q) :
    if l then q + xs.countP (cheap v t) - k ≤
        12*(r + p.sample.countP (cheap v t) - k/12)
    else 12*(r + p.sample.countP (cheap v t) - (k+11)/12) ≤
        q + xs.countP (cheap v t) - k := by
  have step := h.scale t
  cases l
  · exact winners (merge carry step) _
  · exact losers (merge_rev carry step) _

end LinearMatroid.LaminarPackets
